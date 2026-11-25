use std::fs::File;
use std::io::{self, BufRead, BufReader};
#[cfg(not(unix))]
use std::io::{Read, Seek, SeekFrom};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU8, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

const COMPETITION_MEMORY_BYTES: u64 = 30_000_000_000;
const PARALLEL_MEMORY_BYTES: u64 = 128_000_000_000;
const MEMORY_HEADROOM_BYTES: u64 = 384 * 1024 * 1024;
const MEMORY_NON_SOLVER_HEADROOM_BYTES: u64 = 128 * 1024 * 1024;
const MEMORY_RESUME_MARGIN_BYTES: u64 = 128 * 1024 * 1024;
const MAX_SAMPLE_ERRORS: u8 = 3;
const MONITOR_STACK_BYTES: usize = 64 * 1024;
#[allow(clippy::disallowed_methods, reason = "S B305")]
const SAMPLE_INTERVAL: Duration = Duration::from_millis(25);
// Forty monitor samples bound unlimited-limit refresh to approximately one second.
const UNLIMITED_REFRESH_SAMPLES: u8 = 40;
const ACCOUNTING_BUFFER_BYTES: usize = 8192;

/// Whole-run ceiling selected by the competition track.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompetitionMemoryBudget {
    Ordinary,
    Parallel,
}

impl CompetitionMemoryBudget {
    fn ceiling_bytes(self) -> u64 {
        match self {
            Self::Ordinary => COMPETITION_MEMORY_BYTES,
            Self::Parallel => PARALLEL_MEMORY_BYTES,
        }
    }
}

/// Accounting scope of the internal competition governor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AccountingScope {
    Cgroup,
    ProcessOnly,
}

pub(crate) const PRESSURE: u8 = 1;
const RESUME_PRESSURE: u8 = 2;
struct MemorySignal {
    level: Arc<AtomicU8>,
    shutdown: AtomicBool,
    scope: AtomicU8,
}

/// Shared internal runtime signal for a Session.
#[derive(Clone)]
pub struct RuntimeResources {
    signal: Arc<MemorySignal>,
}

impl std::fmt::Debug for RuntimeResources {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("RuntimeResources")
            .field("level", &self.signal.level.load(Ordering::Relaxed))
            .finish_non_exhaustive()
    }
}

impl RuntimeResources {
    #[inline(always)]
    pub fn memory_pressure(&self) -> bool {
        self.signal.level.load(Ordering::Relaxed) & PRESSURE != 0
    }

    pub(crate) fn can_rebuild(&self) -> bool {
        self.signal.level.load(Ordering::Relaxed) == 0
    }

    pub(crate) fn pressure_flag(&self) -> Arc<AtomicU8> {
        Arc::clone(&self.signal.level)
    }
}

pub(crate) const UNMONITORED_LEVEL: u8 = 0;

struct Sampler {
    resources: RuntimeResources,
    reader: Box<dyn FnMut() -> (io::Result<u8>, AccountingScope) + Send>,
    consecutive_errors: u8,
}

fn wait_until(deadline: Instant, finished: &mut impl FnMut() -> bool) -> bool {
    loop {
        if finished() {
            return false;
        }
        #[allow(clippy::disallowed_methods, reason = "S B307")]
        let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
            return true;
        };
        thread::park_timeout(remaining);
    }
}

impl Sampler {
    fn sample(&mut self) {
        let (result, scope) = (self.reader)();
        self.resources
            .signal
            .scope
            .store(scope as u8, Ordering::Relaxed);
        let pressure = match result {
            Ok(pressure) => {
                self.consecutive_errors = 0;
                pressure
            }
            Err(_) => {
                self.consecutive_errors = self.consecutive_errors.saturating_add(1);
                if self.consecutive_errors < MAX_SAMPLE_ERRORS {
                    return;
                }
                PRESSURE | RESUME_PRESSURE
            }
        };
        self.resources
            .signal
            .level
            .store(pressure, Ordering::Relaxed);
    }

    fn run(&mut self, mut finished: impl FnMut() -> bool) {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            #[allow(clippy::disallowed_methods, reason = "S B308")]
            let mut deadline = Instant::now() + SAMPLE_INTERVAL;
            #[allow(clippy::disallowed_methods, reason = "S B309")]
            while wait_until(deadline, &mut finished) {
                self.sample();
                deadline = Instant::now() + SAMPLE_INTERVAL;
            }
        }));
        if let Err(payload) = result {
            std::mem::forget(payload);
            let pressure = self.resources.signal.scope.load(Ordering::Relaxed)
                == AccountingScope::ProcessOnly as u8;
            self.resources
                .signal
                .level
                .store(u8::from(pressure), Ordering::Relaxed);
            #[allow(clippy::disallowed_methods, reason = "S B310")]
            while wait_until(Instant::now() + SAMPLE_INTERVAL, &mut finished) {}
        }
    }
}

/// Owns one process monitor and its Session handles.
pub struct MemoryGovernor {
    resources: RuntimeResources,
    worker: Option<JoinHandle<()>>,
    sampler: Option<Sampler>,
}

impl MemoryGovernor {
    /// Opens accounting under a per-runtime proc path.
    pub fn from_proc(proc: &Path) -> io::Result<Self> {
        let mut accounting = Accounting::discover(proc)?;
        let mut address_space = AddressSpaceAccounting::open(proc)?;
        let pressure = sampled_runtime_pressure(
            &mut accounting,
            &mut address_space,
            MEMORY_HEADROOM_BYTES,
            COMPETITION_MEMORY_BYTES,
        )?;
        let mut governor = Self::with_sampler(accounting.scope(), move || {
            let pressure = sampled_runtime_pressure(
                &mut accounting,
                &mut address_space,
                MEMORY_HEADROOM_BYTES,
                COMPETITION_MEMORY_BYTES,
            );
            (pressure, accounting.scope())
        });
        governor
            .resources
            .signal
            .level
            .store(pressure, Ordering::Relaxed);
        governor.start_monitor()?;
        Ok(governor)
    }

    /// Preflights accounting for monitoring on the CLI main thread.
    pub fn competition_on_main_thread(
        stack_size: usize,
        budget: CompetitionMemoryBudget,
    ) -> io::Result<Self> {
        Self::from_proc_on_main_thread(Path::new("/proc/self"), stack_size, budget)
    }

    /// Preflights a per-runtime proc path without sampling.
    pub fn from_proc_on_main_thread(
        proc: &Path,
        stack_size: usize,
        budget: CompetitionMemoryBudget,
    ) -> io::Result<Self> {
        let headroom = (stack_size as u64).saturating_add(MEMORY_NON_SOLVER_HEADROOM_BYTES);
        let mut accounting = Accounting::prepare(proc)?;
        let address_proc = proc.to_path_buf();
        let mut address_space = None;
        let ceiling = budget.ceiling_bytes();
        Ok(Self::with_sampler(accounting.scope(), move || {
            let pressure = (|| {
                let address = if let Some(address) = &mut address_space {
                    address
                } else {
                    address_space.insert(AddressSpaceAccounting::open(&address_proc)?)
                };
                sampled_runtime_pressure(&mut accounting, address, headroom, ceiling)
            })();
            (pressure, accounting.scope())
        }))
    }

    fn with_sampler(
        scope: AccountingScope,
        reader: impl FnMut() -> (io::Result<u8>, AccountingScope) + Send + 'static,
    ) -> Self {
        let resources = RuntimeResources {
            signal: Arc::new(MemorySignal {
                level: Arc::new(AtomicU8::new(0)),
                shutdown: AtomicBool::new(false),
                scope: AtomicU8::new(scope as u8),
            }),
        };
        Self {
            sampler: Some(Sampler {
                resources: resources.clone(),
                reader: Box::new(reader),
                consecutive_errors: 0,
            }),
            resources,
            worker: None,
        }
    }

    /// Binds one accounting reader to this internal governor.
    pub fn with_pressure_reader(
        scope: AccountingScope,
        mut reader: impl FnMut() -> io::Result<bool> + Send + 'static,
    ) -> io::Result<Self> {
        let pressure = reader()?;
        let mut governor = Self::with_main_thread_pressure_reader(scope, reader);
        governor
            .resources
            .signal
            .level
            .store(u8::from(pressure), Ordering::Relaxed);
        governor.start_monitor()?;
        Ok(governor)
    }

    /// Binds a reader for monitoring on the caller's thread.
    pub fn with_main_thread_pressure_reader(
        scope: AccountingScope,
        mut reader: impl FnMut() -> io::Result<bool> + Send + 'static,
    ) -> Self {
        Self::with_sampler(scope, move || {
            (
                reader().map(|pressure| {
                    if pressure {
                        PRESSURE | RESUME_PRESSURE
                    } else {
                        0
                    }
                }),
                scope,
            )
        })
    }

    fn start_monitor(&mut self) -> io::Result<()> {
        let mut sampler = self.sampler.take().ok_or_else(invalid_accounting)?;
        let signal = Arc::clone(&self.resources.signal);
        self.worker = Some(
            thread::Builder::new()
                .name("axiom-memory".into())
                .stack_size(MONITOR_STACK_BYTES)
                .spawn(move || {
                    sampler.run(|| signal.shutdown.load(Ordering::Relaxed));
                    signal.level.store(PRESSURE, Ordering::Relaxed);
                })?,
        );
        Ok(())
    }

    /// Samples on the caller's thread until the solver worker finishes.
    pub fn monitor_worker<T>(mut self, worker: JoinHandle<T>) -> thread::Result<T> {
        if let Some(mut sampler) = self.sampler.take() {
            sampler.run(|| worker.is_finished());
        }
        worker.join()
    }

    pub fn resources(&self) -> RuntimeResources {
        self.resources.clone()
    }
}

impl Drop for MemoryGovernor {
    fn drop(&mut self) {
        self.resources
            .signal
            .shutdown
            .store(true, Ordering::Relaxed);
        if let Some(worker) = self.worker.take() {
            worker.thread().unpark();
            let _ = worker.join();
        }
        self.resources
            .signal
            .level
            .store(PRESSURE, Ordering::Relaxed);
    }
}

struct CgroupAccounting {
    current: File,
    swap: Option<File>,
    stat: Option<File>,
    stat_path: PathBuf,
    maximum: File,
    procs: Option<File>,
    initial_limit: Option<u64>,
    active: bool,
    refresh_in: u8,
}

impl CgroupAccounting {
    fn open(path: &Path) -> io::Result<Self> {
        let mut maximum = File::open(path.join("memory.max"))?;
        let limit = memory_max(&mut maximum)?;
        Ok(Self {
            current: File::open(path.join("memory.current"))?,
            swap: match File::open(path.join("memory.swap.current")) {
                Ok(file) => Some(file),
                Err(error) if error.kind() == io::ErrorKind::NotFound => None,
                Err(error) => return Err(error),
            },
            stat: None,
            stat_path: path.join("memory.stat"),
            maximum,
            procs: None,
            initial_limit: limit,
            active: limit.is_some(),
            refresh_in: UNLIMITED_REFRESH_SAMPLES,
        })
    }

    /// Opens the cgroup this process belongs to, which also lists its member processes.
    fn open_member(path: &Path) -> io::Result<Self> {
        let mut group = Self::open(path)?;
        group.procs = File::open(path.join("cgroup.procs")).ok();
        Ok(group)
    }

    fn holds_only_this_process(&mut self) -> bool {
        // An unreadable list, or one that overflows the buffer, counts as shared.
        self.procs.as_mut().is_some_and(|procs| {
            read_text(procs, &mut [0; 64], false).is_ok_and(|text| text.lines().count() == 1)
        })
    }

    fn refresh_limit(&mut self) -> io::Result<()> {
        if !self.active {
            self.refresh_in = self.refresh_in.saturating_sub(1);
            if self.refresh_in == 0 {
                self.initial_limit = memory_max(&mut self.maximum)?;
                self.active = self.initial_limit.is_some();
                self.refresh_in = UNLIMITED_REFRESH_SAMPLES;
            }
        }
        Ok(())
    }

    #[cfg(test)]
    fn pressured(&mut self) -> io::Result<bool> {
        self.pressured_with_reserve(MEMORY_HEADROOM_BYTES, None)
    }

    /// Compares this group's usage with its own limit, lowered to `ceiling` when the usage is this
    /// run's alone.
    fn pressured_with_reserve(&mut self, reserve: u64, ceiling: Option<u64>) -> io::Result<bool> {
        let limit = if self.active {
            match self.initial_limit.take() {
                Some(limit) => Some(limit),
                None => memory_max(&mut self.maximum)?,
            }
        } else {
            None
        };
        let limit = match (limit, ceiling) {
            (Some(limit), ceiling) => limit.min(ceiling.unwrap_or(u64::MAX)),
            (None, Some(ceiling)) => ceiling,
            (None, None) => return Ok(false),
        }
        .saturating_sub(reserve);
        let current = read_number(&mut self.current)?;
        let swap = match &mut self.swap {
            Some(file) => read_number(file)?,
            None => 0,
        };
        if current.checked_add(swap).ok_or_else(invalid_accounting)? < limit {
            return Ok(false);
        }
        if self.stat.is_none() {
            self.stat = Some(File::open(&self.stat_path)?);
        }
        let mut buffer = [0; ACCOUNTING_BUFFER_BYTES];
        let reclaimable = match read_text(self.stat.as_mut().unwrap(), &mut buffer, false) {
            Ok(text) => reclaimable_file_cache(text).unwrap_or(0),
            Err(error) if error.kind() == io::ErrorKind::InvalidData => 0,
            Err(error) => return Err(error),
        };
        Ok(current
            .saturating_sub(reclaimable)
            .checked_add(swap)
            .ok_or_else(invalid_accounting)?
            >= limit)
    }
}

struct AddressSpaceAccounting {
    limits: File,
    status: File,
}

impl AddressSpaceAccounting {
    fn open(proc: &Path) -> io::Result<Option<Self>> {
        match File::open(proc.join("limits")) {
            Ok(limits) => Ok(Some(Self {
                limits,
                status: File::open(proc.join("status"))?,
            })),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error),
        }
    }

    fn sampled_pressure(&mut self, headroom: u64) -> io::Result<u8> {
        let mut buffer = [0; ACCOUNTING_BUFFER_BYTES];
        let text = read_text(&mut self.limits, &mut buffer, false)?;
        let maximum = address_space_limit(text)?;
        let Some(maximum) = maximum else {
            return Ok(0);
        };
        let usage = virtual_size(&mut self.status)?;
        let pressured = |reserve| usage >= maximum.saturating_sub(reserve);
        Ok((u8::from(pressured(headroom)) * PRESSURE)
            | (u8::from(pressured(
                headroom.saturating_add(MEMORY_RESUME_MARGIN_BYTES),
            )) * RESUME_PRESSURE))
    }
}

fn sampled_runtime_pressure(
    accounting: &mut Accounting,
    address_space: &mut Option<AddressSpaceAccounting>,
    headroom: u64,
    ceiling: u64,
) -> io::Result<u8> {
    let pressure = accounting.sampled_pressure_with_headroom(headroom, ceiling)?;
    Ok(pressure
        | match address_space.as_mut() {
            Some(address_space) => address_space.sampled_pressure(headroom)?,
            None => 0,
        })
}

fn address_space_limit(text: &str) -> io::Result<Option<u64>> {
    if !text.ends_with('\n') {
        return Err(invalid_accounting());
    }
    let mut limit = None;
    for line in text.lines() {
        let mut fields = line.split_whitespace();
        if fields.next() != Some("Max")
            || fields.next() != Some("address")
            || fields.next() != Some("space")
        {
            continue;
        }
        if limit.is_some() {
            return Err(invalid_accounting());
        }
        let soft = fields.next().ok_or_else(invalid_accounting)?;
        let hard = fields.next().ok_or_else(invalid_accounting)?;
        if fields.next() != Some("bytes") || fields.next().is_some() {
            return Err(invalid_accounting());
        }
        let parse = |value: &str| -> io::Result<Option<u64>> {
            if value == "unlimited" {
                Ok(None)
            } else if !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()) {
                value.parse().map(Some).map_err(|_| invalid_accounting())
            } else {
                Err(invalid_accounting())
            }
        };
        let soft = parse(soft)?;
        let _ = parse(hard)?;
        limit = Some(soft);
    }
    limit.ok_or_else(invalid_accounting)
}

fn virtual_size(file: &mut File) -> io::Result<u64> {
    let mut buffer = [0; ACCOUNTING_BUFFER_BYTES];
    let text = read_text(file, &mut buffer, false)?;
    if !text.ends_with('\n') {
        return Err(invalid_accounting());
    }
    let mut size = None;
    for line in text.lines() {
        let mut fields = line.split_whitespace();
        if fields.next() != Some("VmSize:") {
            continue;
        }
        if size.is_some() {
            return Err(invalid_accounting());
        }
        size = Some(process_memory_field(&mut fields)?);
    }
    size.ok_or_else(invalid_accounting)
}

/// One sample's view of this run's own usage: whether its cgroup holds only this process, read
/// once, and its resident and swapped memory, parsed at most once.
struct OwnUsage<'a> {
    owned: bool,
    status: Option<&'a mut File>,
    process: Option<u64>,
}

impl<'a> OwnUsage<'a> {
    fn new(groups: &mut [CgroupAccounting], status: Option<&'a mut File>) -> Self {
        Self {
            owned: groups
                .first_mut()
                .is_some_and(CgroupAccounting::holds_only_this_process),
            status,
            process: None,
        }
    }

    fn process(&mut self) -> io::Result<u64> {
        if let Some(usage) = self.process {
            return Ok(usage);
        }
        let status = self.status.as_deref_mut().ok_or_else(invalid_accounting)?;
        let usage = process_usage(status)?;
        self.process = Some(usage);
        Ok(usage)
    }
}

/// Applies each finite cgroup's own limit to that cgroup's usage and the run ceiling to this
/// process's usage: its own cgroup's when no other process shares it, else its resident and
/// swapped memory.
fn cgroups_pressured(
    groups: &mut [CgroupAccounting],
    own: &mut OwnUsage<'_>,
    reserve: u64,
    ceiling: u64,
) -> io::Result<bool> {
    for (index, group) in groups.iter_mut().enumerate() {
        let own_ceiling = (own.owned && index == 0).then_some(ceiling);
        if group.pressured_with_reserve(reserve, own_ceiling)? {
            return Ok(true);
        }
    }
    if own.owned {
        return Ok(false);
    }
    Ok(own.process()? >= ceiling.saturating_sub(reserve))
}

enum Accounting {
    Cgroup {
        groups: Vec<CgroupAccounting>,
        status: Option<File>,
    },
    Process(File),
    Watching {
        groups: Vec<CgroupAccounting>,
        status: File,
    },
    Deferred {
        proc: PathBuf,
        status: Option<File>,
    },
}

impl Accounting {
    fn prepare(proc: &Path) -> io::Result<Self> {
        match File::open(proc.join("status")) {
            Ok(status) => Ok(Self::Deferred {
                proc: proc.to_owned(),
                status: Some(status),
            }),
            Err(_) => Self::discover(proc),
        }
    }

    fn discover(proc: &Path) -> io::Result<Self> {
        if let Ok(groups) = discover_cgroups(proc) {
            if !groups.is_empty() {
                return if groups.iter().any(|group| group.active) {
                    Ok(Self::Cgroup {
                        groups,
                        status: File::open(proc.join("status")).ok(),
                    })
                } else {
                    Ok(Self::Watching {
                        groups,
                        status: File::open(proc.join("status"))?,
                    })
                };
            }
        }
        let status = File::open(proc.join("status"))?;
        Ok(Self::Process(status))
    }

    fn scope(&self) -> AccountingScope {
        match self {
            Self::Cgroup { .. } => AccountingScope::Cgroup,
            Self::Process(_) | Self::Watching { .. } | Self::Deferred { .. } => {
                AccountingScope::ProcessOnly
            }
        }
    }

    #[cfg(test)]
    fn sampled_pressure(&mut self) -> io::Result<u8> {
        self.sampled_pressure_with_headroom(MEMORY_HEADROOM_BYTES, COMPETITION_MEMORY_BYTES)
    }

    fn sampled_pressure_with_headroom(&mut self, headroom: u64, ceiling: u64) -> io::Result<u8> {
        let resume_reserve = headroom.saturating_add(MEMORY_RESUME_MARGIN_BYTES);
        let (pressure, resume_pressure) =
            self.pressured_with_reserves(headroom, Some(resume_reserve), ceiling)?;
        Ok((u8::from(pressure) * PRESSURE) | (u8::from(resume_pressure) * RESUME_PRESSURE))
    }

    #[cfg(test)]
    fn pressured(&mut self) -> io::Result<bool> {
        self.pressured_with_headroom(MEMORY_HEADROOM_BYTES, COMPETITION_MEMORY_BYTES)
    }

    #[cfg(test)]
    fn pressured_with_headroom(&mut self, headroom: u64, ceiling: u64) -> io::Result<bool> {
        Ok(self.pressured_with_reserves(headroom, None, ceiling)?.0)
    }

    /// Reads one sample and compares it with the stop reserve and, when given, the resume reserve.
    fn pressured_with_reserves(
        &mut self,
        headroom: u64,
        resume_reserve: Option<u64>,
        ceiling: u64,
    ) -> io::Result<(bool, bool)> {
        if let Self::Deferred { proc, status } = self {
            let groups = discover_cgroups(proc).unwrap_or_default();
            *self = if groups.is_empty() {
                Self::Process(status.take().ok_or_else(invalid_accounting)?)
            } else if groups.iter().any(|group| group.active) {
                Self::Cgroup {
                    groups,
                    status: status.take(),
                }
            } else {
                Self::Watching {
                    groups,
                    status: status.take().ok_or_else(invalid_accounting)?,
                }
            };
        }
        match self {
            Self::Cgroup { groups, .. } | Self::Watching { groups, .. } => {
                for group in groups {
                    group.refresh_limit()?;
                }
            }
            _ => {}
        }
        if let Self::Watching { groups, .. } = self {
            if groups.iter().any(|group| group.active) {
                let unfilled = Self::Cgroup {
                    groups: Vec::new(),
                    status: None,
                };
                if let Self::Watching { groups, status } = std::mem::replace(self, unfilled) {
                    *self = Self::Cgroup {
                        groups,
                        status: Some(status),
                    };
                }
            }
        }
        match self {
            Self::Cgroup { groups, status } => {
                let mut own = OwnUsage::new(groups, status.as_mut());
                let pressure = cgroups_pressured(groups, &mut own, headroom, ceiling);
                for group in groups.iter_mut() {
                    group.initial_limit = None;
                }
                let pressure = pressure?;
                let resume_pressure = match resume_reserve {
                    Some(reserve) if !pressure => {
                        cgroups_pressured(groups, &mut own, reserve, ceiling)?
                    }
                    _ => pressure,
                };
                Ok((pressure, resume_pressure))
            }
            Self::Process(status) | Self::Watching { status, .. } => {
                let usage = process_usage(status)?;
                let resume_reserve = resume_reserve.unwrap_or(headroom);
                Ok((
                    usage >= ceiling.saturating_sub(headroom),
                    usage >= ceiling.saturating_sub(resume_reserve),
                ))
            }
            Self::Deferred { .. } => Err(invalid_accounting()),
        }
    }
}

fn discover_cgroups(proc: &Path) -> io::Result<Vec<CgroupAccounting>> {
    discover_cgroups_at(proc, Path::new("/sys/fs/cgroup"))
}

fn discover_cgroups_at(proc: &Path, canonical: &Path) -> io::Result<Vec<CgroupAccounting>> {
    let mut buffer = [0; ACCOUNTING_BUFFER_BYTES];
    let membership = read_text(&mut File::open(proc.join("cgroup"))?, &mut buffer, true)?;
    let member = membership
        .lines()
        .find_map(|line| line.strip_prefix("0::"))
        .ok_or_else(invalid_accounting)?;
    let member = Path::new(member);
    if !member.is_absolute() || member.components().any(|c| c == Component::ParentDir) {
        return Err(invalid_accounting());
    }
    let path = canonical.join(member.strip_prefix("/").map_err(|_| invalid_accounting())?);
    if let Ok(first) = CgroupAccounting::open_member(&path) {
        return cgroup_ancestors(canonical, path, Some(first));
    }
    let mut mounts = BufReader::with_capacity(2048, File::open(proc.join("mountinfo"))?);
    let mut line = String::new();
    while {
        line.clear();
        mounts.read_line(&mut line)? != 0
    } {
        if !line.contains(" - cgroup2 ") {
            continue;
        }
        let Some((fields, filesystem)) = line.split_once(" - ") else {
            continue;
        };
        if filesystem.split_whitespace().next() != Some("cgroup2") {
            continue;
        }
        let mut fields = fields.split_whitespace().skip(3);
        let root = unescape_mount(fields.next().ok_or_else(invalid_accounting)?)?;
        let mount = unescape_mount(fields.next().ok_or_else(invalid_accounting)?)?;
        let Ok(relative) = member.strip_prefix(&root) else {
            continue;
        };
        let path = mount.join(relative);
        let first = match CgroupAccounting::open_member(&path) {
            Ok(first) => Some(first),
            Err(error) if error.kind() == io::ErrorKind::NotFound => None,
            Err(error) => return Err(error),
        };
        return cgroup_ancestors(&mount, path, first);
    }
    Ok(Vec::new())
}

fn cgroup_ancestors(
    mount: &Path,
    mut path: PathBuf,
    first: Option<CgroupAccounting>,
) -> io::Result<Vec<CgroupAccounting>> {
    let mut groups = Vec::new();
    if let Some(group) = first {
        groups.push(group);
    }
    while path != mount {
        if !path.pop() {
            return Err(invalid_accounting());
        }
        // A missing controller at an ancestor does not invalidate a finite child.
        match CgroupAccounting::open(&path) {
            Ok(group) => groups.push(group),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
    }
    Ok(groups)
}

fn unescape_mount(value: &str) -> io::Result<PathBuf> {
    let mut bytes = Vec::with_capacity(value.len());
    let mut source = value.as_bytes().iter().copied();
    while let Some(byte) = source.next() {
        if byte != b'\\' {
            bytes.push(byte);
        } else {
            let mut decoded = 0u8;
            for _ in 0..3 {
                let digit = source
                    .next()
                    .filter(|b| (b'0'..=b'7').contains(b))
                    .ok_or_else(invalid_accounting)?;
                decoded = decoded
                    .checked_mul(8)
                    .and_then(|v| v.checked_add(digit - b'0'))
                    .ok_or_else(invalid_accounting)?;
            }
            bytes.push(decoded);
        }
    }
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        Ok(std::ffi::OsString::from_vec(bytes).into())
    }
    #[cfg(not(unix))]
    {
        Ok(String::from_utf8(bytes)
            .map_err(|_| invalid_accounting())?
            .into())
    }
}

fn invalid_accounting() -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, "invalid memory accounting")
}

fn read_text<'a>(file: &mut File, buffer: &'a mut [u8], scalar: bool) -> io::Result<&'a str> {
    #[cfg(not(unix))]
    file.seek(SeekFrom::Start(0))?;
    let mut used = 0;
    loop {
        if used == buffer.len() {
            return Err(invalid_accounting());
        }
        let count = read_chunk(file, &mut buffer[used..], used)?;
        if count == 0 {
            break;
        }
        used += count;
        if used == buffer.len() {
            return Err(invalid_accounting());
        }
        if scalar && buffer[used - 1] == b'\n' {
            break;
        }
    }
    std::str::from_utf8(&buffer[..used]).map_err(|_| invalid_accounting())
}

/// Reads a whole text file that may be longer than the fixed accounting buffer.
fn read_long_text(file: &mut File) -> io::Result<String> {
    #[cfg(not(unix))]
    file.seek(SeekFrom::Start(0))?;
    let mut bytes = vec![0; 2 * ACCOUNTING_BUFFER_BYTES];
    let mut used = 0;
    loop {
        if used == bytes.len() {
            bytes.resize(2 * used, 0);
        }
        let count = read_chunk(file, &mut bytes[used..], used)?;
        if count == 0 {
            break;
        }
        used += count;
    }
    bytes.truncate(used);
    String::from_utf8(bytes).map_err(|_| invalid_accounting())
}

fn read_chunk(file: &mut File, buffer: &mut [u8], offset: usize) -> io::Result<usize> {
    loop {
        #[cfg(unix)]
        let result = {
            use std::os::unix::fs::FileExt;
            file.read_at(buffer, offset as u64)
        };
        #[cfg(not(unix))]
        let result = {
            let _ = offset;
            file.read(buffer)
        };
        match result {
            Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
            result => return result,
        }
    }
}

fn read_number(file: &mut File) -> io::Result<u64> {
    read_text(file, &mut [0; 64], true)?
        .trim()
        .parse()
        .map_err(|_| invalid_accounting())
}

fn memory_max(file: &mut File) -> io::Result<Option<u64>> {
    match read_text(file, &mut [0; 64], true)?.trim() {
        "max" => Ok(None),
        value => value.parse().map(Some).map_err(|_| invalid_accounting()),
    }
}

fn reclaimable_file_cache(text: &str) -> io::Result<u64> {
    let mut values = [None; 4];
    for line in text.lines() {
        let mut fields = line.split_whitespace();
        let index = match fields.next() {
            Some("active_file") => 0,
            Some("inactive_file") => 1,
            Some("file_dirty") => 2,
            Some("file_writeback") => 3,
            _ => continue,
        };
        let value = fields
            .next()
            .ok_or_else(invalid_accounting)?
            .parse::<u64>()
            .map_err(|_| invalid_accounting())?;
        if fields.next().is_some() || values[index].replace(value).is_some() {
            return Err(invalid_accounting());
        }
    }
    let [Some(active), Some(inactive), Some(dirty), Some(writeback)] = values else {
        return Err(invalid_accounting());
    };
    let file = active
        .checked_add(inactive)
        .ok_or_else(invalid_accounting)?;
    let modified = dirty
        .checked_add(writeback)
        .ok_or_else(invalid_accounting)?;
    Ok(file.saturating_sub(modified))
}

fn process_memory_field(fields: &mut std::str::SplitWhitespace<'_>) -> io::Result<u64> {
    let value = fields.next().ok_or_else(invalid_accounting)?;
    if value.is_empty() || !value.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(invalid_accounting());
    }
    let value: u64 = value.parse().map_err(|_| invalid_accounting())?;
    if fields.next() != Some("kB") || fields.next().is_some() {
        return Err(invalid_accounting());
    }
    value.checked_mul(1024).ok_or_else(invalid_accounting)
}

fn process_usage(file: &mut File) -> io::Result<u64> {
    let mut buffer = [0; ACCOUNTING_BUFFER_BYTES];
    match read_text(file, &mut buffer, false) {
        Ok(text) => resident_and_swap(text),
        // A status longer than the buffer, such as one listing many supplementary groups.
        Err(error) if error.kind() == io::ErrorKind::InvalidData => {
            resident_and_swap(&read_long_text(file)?)
        }
        Err(error) => Err(error),
    }
}

fn resident_and_swap(text: &str) -> io::Result<u64> {
    if !text.ends_with('\n') {
        return Err(invalid_accounting());
    }
    let mut rss = None;
    let mut swap = None;
    for line in text.lines() {
        let mut fields = line.split_whitespace();
        let target = match fields.next() {
            Some("VmRSS:") => &mut rss,
            Some("VmSwap:") => &mut swap,
            _ => continue,
        };
        if target.is_some() {
            return Err(invalid_accounting());
        }
        *target = Some(process_memory_field(&mut fields)?);
    }
    rss.zip(swap)
        .and_then(|(rss, swap)| rss.checked_add(swap))
        .ok_or_else(invalid_accounting)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_control::{CheckControl, ResourceKind, StopReason};
    use crate::query::{CheckLimits, ProofMode, SessionConfig};
    use crate::session::{CheckStatus, Session, UnknownReason};
    use std::sync::atomic::{AtomicU8, AtomicUsize};
    use std::time::Instant;

    static NEXT_FIXTURE: AtomicUsize = AtomicUsize::new(0);

    #[test]
    fn main_thread_address_space_reads_are_deferred_until_sampling() {
        let fixture = Fixture::new();
        fixture.write("proc/limits", "not sampled at startup");
        fixture.write(
            "proc/status",
            "VmRSS: 1 kB\nVmSwap: 0 kB\nVmSize: 655360 kB\n",
        );
        let mut governor = MemoryGovernor::from_proc_on_main_thread(
            &fixture.0.join("proc"),
            256 * 1024 * 1024,
            CompetitionMemoryBudget::Ordinary,
        )
        .unwrap();
        assert!(!governor.resources().memory_pressure());
        fixture.write(
            "proc/limits",
            "Max address space 1073741824 unlimited bytes\n",
        );
        governor.sampler.as_mut().unwrap().sample();
        assert!(governor.resources().memory_pressure());
    }

    #[test]
    fn finite_address_space_limit_stops_both_governors_and_preserves_recovery_margin() {
        let fixture = Fixture::new();
        fixture.write(
            "proc/limits",
            "Limit Soft Limit Hard Limit Units\nMax address space 1073741824 unlimited bytes\n",
        );
        fixture.write(
            "proc/status",
            "VmRSS: 1 kB\nVmSwap: 0 kB\nVmSize: 655360 kB\n",
        );
        let governor = MemoryGovernor::from_proc(&fixture.0.join("proc")).unwrap();
        assert!(governor.resources().memory_pressure());
        drop(governor);
        let mut governor = MemoryGovernor::from_proc_on_main_thread(
            &fixture.0.join("proc"),
            256 * 1024 * 1024,
            CompetitionMemoryBudget::Ordinary,
        )
        .unwrap();
        governor.sampler.as_mut().unwrap().sample();
        assert!(governor.resources().memory_pressure());
        assert!(!governor.resources().can_rebuild());
        fixture.write(
            "proc/status",
            "VmRSS: 1 kB\nVmSwap: 0 kB\nVmSize: 655359 kB\n",
        );
        governor.sampler.as_mut().unwrap().sample();
        assert!(!governor.resources().memory_pressure());
        assert!(!governor.resources().can_rebuild());
        fixture.write(
            "proc/status",
            "VmRSS: 1 kB\nVmSwap: 0 kB\nVmSize: 524287 kB\n",
        );
        governor.sampler.as_mut().unwrap().sample();
        assert!(governor.resources().can_rebuild());
    }

    #[test]
    fn unlimited_address_space_preserves_resident_pressure_and_invalid_size_refuses() {
        let fixture = Fixture::new();
        fixture.write(
            "proc/limits",
            "Max address space unlimited unlimited bytes\n",
        );
        fixture.write(
            "proc/status",
            "VmRSS: 30000000 kB\nVmSwap: 0 kB\nVmSize: 0 kB\n",
        );
        let mut accounting =
            Accounting::Process(File::open(fixture.0.join("proc/status")).unwrap());
        let mut address = AddressSpaceAccounting::open(&fixture.0.join("proc")).unwrap();
        assert_ne!(
            sampled_runtime_pressure(&mut accounting, &mut address, 0, COMPETITION_MEMORY_BYTES)
                .unwrap()
                & PRESSURE,
            0
        );
        fixture.write("proc/status", "VmRSS: 0 kB\nVmSwap: 0 kB\nVmSize: 0 kB\n");
        assert_eq!(
            sampled_runtime_pressure(&mut accounting, &mut address, 0, COMPETITION_MEMORY_BYTES)
                .unwrap(),
            0
        );
        fixture.write("proc/limits", "Max address space 1024 unlimited bytes\n");
        fixture.write("proc/status", "VmSize: 1 kB\n");
        let mut address = AddressSpaceAccounting::open(&fixture.0.join("proc"))
            .unwrap()
            .unwrap();
        assert_ne!(address.sampled_pressure(0).unwrap() & PRESSURE, 0);
        for text in [
            "VmSize: +1 kB\n",
            "VmSize: 1 MB\n",
            "VmSize: 1 kB\nVmSize: 2 kB\n",
            "VmSize: 1 kB",
        ] {
            fixture.write("proc/status", text);
            assert!(address.sampled_pressure(0).is_err(), "{text:?}");
        }
    }

    struct Fixture(PathBuf);

    impl Fixture {
        fn new() -> Self {
            let path = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("target/runtime-memory-tests")
                .join(format!(
                    "{}-{}",
                    std::process::id(),
                    NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed)
                ));
            std::fs::create_dir_all(&path).unwrap();
            Self(path)
        }

        fn write(&self, path: &str, value: &str) {
            let path = self.0.join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, value).unwrap();
        }

        fn limit(&self, path: &str, threshold: &str) {
            let maximum = match threshold.parse::<u64>() {
                Ok(value) => (value + MEMORY_HEADROOM_BYTES).to_string(),
                Err(_) => threshold.to_owned(),
            };
            self.write(path, &maximum);
        }

        fn group(&self, path: &str, threshold: &str, current: &str, swap: &str) {
            self.limit(&format!("{path}/memory.max"), threshold);
            self.write(
                &format!("{path}/memory.stat"),
                "active_file 0\ninactive_file 0\nfile_dirty 0\nfile_writeback 0\n",
            );
            for (name, value) in [("memory.current", current), ("memory.swap.current", swap)] {
                self.write(&format!("{path}/{name}"), value);
            }
            self.write(&format!("{path}/cgroup.procs"), "1\n");
        }

        fn mount(&self, root: &str, member: &str) {
            self.write("proc/cgroup", &format!("0::{member}\n"));
            let mount = self
                .0
                .join("cgroup mount")
                .display()
                .to_string()
                .replace(' ', "\\040");
            self.write(
                "proc/mountinfo",
                &format!("1 0 0:1 {root} {mount} rw - cgroup2 cgroup rw\n"),
            );
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            std::fs::remove_dir_all(&self.0).unwrap();
        }
    }

    fn wait_pressure(resources: &RuntimeResources, expected: bool) {
        let start = Instant::now();
        while resources.memory_pressure() != expected {
            assert!(
                start.elapsed() < Duration::from_secs(5),
                "monitor did not sample"
            );
            thread::sleep(Duration::from_millis(1));
        }
    }

    #[test]
    fn address_space_limit_uses_soft_bytes_and_rejects_malformed_accounting() {
        assert_eq!(
            address_space_limit("Max address space 2048 4096 bytes\n").unwrap(),
            Some(2048)
        );
        assert_eq!(
            address_space_limit("Max address space unlimited unlimited bytes\n").unwrap(),
            None
        );
        for text in [
            "Max address space 2048 4096 kB\n",
            "Max address space -1 4096 bytes\n",
            "Max address space 2048 4096 bytes",
            "Max address space 2048 4096 bytes\nMax address space 2048 4096 bytes\n",
            "Max address space 18446744073709551616 unlimited bytes\n",
        ] {
            assert!(address_space_limit(text).is_err(), "{text:?}");
        }
    }

    fn address_space_fixture(fixture: &Fixture, soft: &str, size_kib: u64) {
        fixture.write(
            "proc/limits",
            &format!("Max address space {soft} unlimited bytes\n"),
        );
        fixture.write(
            "proc/status",
            &format!("VmSize: {size_kib} kB\nVmRSS: 0 kB\nVmSwap: 0 kB\n"),
        );
    }

    #[test]
    fn address_space_sampling_observes_virtual_growth_and_changed_soft_limits() {
        let fixture = Fixture::new();
        address_space_fixture(&fixture, "536870912", 65_536);
        let mut accounting = AddressSpaceAccounting::open(&fixture.0.join("proc"))
            .unwrap()
            .unwrap();
        assert_eq!(
            accounting.sampled_pressure(MEMORY_HEADROOM_BYTES).unwrap() & PRESSURE,
            0
        );
        address_space_fixture(&fixture, "536870912", 131_072);
        assert_ne!(
            accounting.sampled_pressure(MEMORY_HEADROOM_BYTES).unwrap() & PRESSURE,
            0
        );
        address_space_fixture(&fixture, "1073741824", 131_072);
        assert_eq!(
            accounting.sampled_pressure(MEMORY_HEADROOM_BYTES).unwrap(),
            0
        );
        address_space_fixture(&fixture, "unlimited", 131_072);
        assert_eq!(
            accounting.sampled_pressure(MEMORY_HEADROOM_BYTES).unwrap(),
            0
        );
        fixture.write("proc/limits", "Max address space broken unlimited bytes\n");
        assert!(accounting.sampled_pressure(MEMORY_HEADROOM_BYTES).is_err());
    }

    #[test]
    fn finite_address_space_stops_cgroup_checks_and_new_controls_recover() {
        let fixture = Fixture::new();
        fixture.mount("/", "/leaf");
        fixture.group("cgroup mount", "1000000000", "0", "0");
        fixture.group("cgroup mount/leaf", "1000000000", "0", "0");
        address_space_fixture(&fixture, "536870912", 65_536);
        let governor = MemoryGovernor::from_proc(&fixture.0.join("proc")).unwrap();
        let resources = governor.resources();
        assert_eq!(
            resources.signal.scope.load(Ordering::Relaxed),
            AccountingScope::Cgroup as u8
        );
        let control = CheckControl::with_runtime(&CheckLimits::default(), Some(resources.clone()));
        assert_eq!(control.poll(), Ok(()));
        address_space_fixture(&fixture, "536870912", 131_072);
        wait_pressure(&resources, true);
        assert_eq!(
            control.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
        address_space_fixture(&fixture, "1073741824", 65_536);
        wait_pressure(&resources, false);
        assert_eq!(
            control.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
        let fresh = CheckControl::with_runtime(&CheckLimits::default(), Some(resources));
        assert_eq!(fresh.poll(), Ok(()));
    }

    #[test]
    fn address_space_is_sampled_by_the_main_thread_governor() {
        let fixture = Fixture::new();
        address_space_fixture(&fixture, "268435456", 131_072);
        let mut governor = MemoryGovernor::from_proc_on_main_thread(
            &fixture.0.join("proc"),
            0,
            CompetitionMemoryBudget::Ordinary,
        )
        .unwrap();
        governor.start_monitor().unwrap();
        wait_pressure(&governor.resources(), true);
    }

    #[test]
    fn virtual_size_accounting_rejects_missing_duplicate_or_invalid_units() {
        let fixture = Fixture::new();
        fixture.write("proc/status", "VmSize: 3 kB\nVmRSS: 0 kB\nVmSwap: 0 kB\n");
        let mut status = File::open(fixture.0.join("proc/status")).unwrap();
        assert_eq!(virtual_size(&mut status).unwrap(), 3072);
        for text in [
            "VmRSS: 3 kB\n",
            "VmSize: 3 kB\nVmSize: 3 kB\n",
            "VmSize: 3 MB\n",
            "VmSize: -1 kB\n",
            "VmSize: 18446744073709551615 kB\n",
        ] {
            fixture.write("proc/status", text);
            assert!(virtual_size(&mut status).is_err(), "{text:?}");
        }
    }

    #[test]
    fn canonical_cgroup_avoids_mountinfo_and_retains_descriptors() {
        let fixture = Fixture::new();
        fixture.write("proc/cgroup", "0::/leaf\n");
        fixture.group("canonical", "1000", "100", "0");
        fixture.group("canonical/leaf", "800", "700", "100");
        let groups =
            discover_cgroups_at(&fixture.0.join("proc"), &fixture.0.join("canonical")).unwrap();
        assert_eq!(groups.len(), 2);
        let mut accounting = Accounting::Cgroup {
            groups,
            status: None,
        };
        assert!(accounting.pressured().unwrap());
        std::fs::remove_file(fixture.0.join("canonical/leaf/memory.swap.current")).unwrap();
        fixture.write("canonical/leaf/memory.swap.current", "0");
        assert!(accounting.pressured().unwrap());
    }

    #[test]
    fn canonical_cgroup_failure_uses_namespace_mountinfo() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount/leaf", "800", "700", "100");
        let groups = discover_cgroups_at(
            &fixture.0.join("proc"),
            &fixture.0.join("missing-canonical"),
        )
        .unwrap();
        assert_eq!(groups.len(), 1);
        let mut accounting = Accounting::Cgroup {
            groups,
            status: None,
        };
        assert!(accounting.pressured().unwrap());
    }

    #[test]
    fn finite_cgroup_counts_swap_ancestors_and_changed_limits() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount", "1000", "100", "0");
        fixture.group("cgroup mount/leaf", "800", "700", "100");
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
        assert!(accounting.pressured().unwrap());
        fixture.write("cgroup mount/leaf/memory.swap.current", "0");
        fixture.limit("cgroup mount/memory.max", "100");
        assert!(accounting.pressured().unwrap());
        fixture.limit("cgroup mount/memory.max", "1000");
        assert!(!accounting.pressured().unwrap());
        fixture.write("cgroup mount/memory.current", "1000");
        assert!(accounting.pressured().unwrap());
        fixture.write("cgroup mount/memory.current", "100");
        fixture.limit("cgroup mount/leaf/memory.max", "700");
        assert!(accounting.pressured().unwrap());
        fixture.limit("cgroup mount/leaf/memory.max", "max");
        assert!(!accounting.pressured().unwrap());
        fixture.write(
            "cgroup mount/leaf/memory.current",
            &(COMPETITION_MEMORY_BYTES - 1).to_string(),
        );
        fixture.write("cgroup mount/leaf/memory.swap.current", "1");
        assert!(accounting.pressured().unwrap());
    }

    #[test]
    fn unlimited_ancestor_becomes_finite_after_discovery() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount", "max", "200000000", "0");
        fixture.group("cgroup mount/leaf", "400000000", "100", "0");
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
        assert_eq!(accounting.sampled_pressure().unwrap(), 0);
        for _ in 0..UNLIMITED_REFRESH_SAMPLES * 2 {
            assert_eq!(accounting.sampled_pressure().unwrap(), 0);
        }
        fixture.limit("cgroup mount/memory.max", "200000000");
        for _ in 0..UNLIMITED_REFRESH_SAMPLES - 2 {
            assert_eq!(accounting.sampled_pressure().unwrap(), 0);
        }
        assert_eq!(
            accounting.sampled_pressure().unwrap(),
            PRESSURE | RESUME_PRESSURE
        );
        fixture.limit("cgroup mount/memory.max", "400000000");
        assert_eq!(accounting.sampled_pressure().unwrap(), 0);
    }

    #[test]
    fn process_only_governor_detects_late_finite_limit_and_resume_margin() {
        for deferred in [false, true] {
            let fixture = Fixture::new();
            fixture.mount("/namespace", "/namespace/leaf");
            fixture.group("cgroup mount", "max", "200000000", "0");
            fixture.group("cgroup mount/leaf", "max", "100", "0");
            fixture.write("proc/status", "VmRSS: 42 kB\nVmSwap: 3 kB\n");
            let mut accounting = if deferred {
                Accounting::prepare(&fixture.0.join("proc"))
            } else {
                Accounting::discover(&fixture.0.join("proc"))
            }
            .unwrap();
            assert_eq!(accounting.scope(), AccountingScope::ProcessOnly);
            let mut governor = MemoryGovernor::with_sampler(accounting.scope(), move || {
                let pressure = accounting.sampled_pressure();
                (pressure, accounting.scope())
            });
            let resources = governor.resources();
            governor.sampler.as_mut().unwrap().sample();
            fixture.limit("cgroup mount/memory.max", "300000000");
            for _ in 0..UNLIMITED_REFRESH_SAMPLES - 1 {
                governor.sampler.as_mut().unwrap().sample();
            }
            assert_eq!(
                resources.signal.scope.load(Ordering::Relaxed),
                AccountingScope::Cgroup as u8
            );
            assert!(!resources.memory_pressure());
            assert!(!resources.can_rebuild());
            fixture.limit("cgroup mount/memory.max", "200000000");
            governor.sampler.as_mut().unwrap().sample();
            assert!(resources.memory_pressure());
            fixture.limit("cgroup mount/memory.max", "400000000");
            governor.sampler.as_mut().unwrap().sample();
            assert!(!resources.memory_pressure());
            assert!(resources.can_rebuild());
        }
    }

    #[test]
    fn late_finite_limit_uses_selected_track_ceiling_and_lower_cgroup_limit() {
        for budget in [
            CompetitionMemoryBudget::Ordinary,
            CompetitionMemoryBudget::Parallel,
        ] {
            for deferred in [false, true] {
                for finite_child in [false, true] {
                    let fixture = Fixture::new();
                    fixture.mount("/namespace", "/namespace/leaf");
                    fixture.group("cgroup mount", "max", "0", "0");
                    fixture.group("cgroup mount/leaf", "max", "0", "0");
                    fixture.write("proc/status", "VmRSS: 0 kB\nVmSwap: 0 kB\n");
                    let ceiling = budget.ceiling_bytes();
                    if finite_child {
                        fixture.write("cgroup mount/leaf/memory.max", &(ceiling * 4).to_string());
                    }
                    let mut accounting = if deferred {
                        Accounting::prepare(&fixture.0.join("proc"))
                    } else {
                        Accounting::discover(&fixture.0.join("proc"))
                    }
                    .unwrap();
                    let mut governor =
                        MemoryGovernor::with_sampler(accounting.scope(), move || {
                            let pressure = accounting
                                .sampled_pressure_with_headroom(MEMORY_HEADROOM_BYTES, ceiling);
                            (pressure, accounting.scope())
                        });
                    let resources = governor.resources();
                    governor.sampler.as_mut().unwrap().sample();
                    assert!(!resources.memory_pressure());
                    assert!(resources.can_rebuild());
                    fixture.write("cgroup mount/memory.max", &(ceiling * 2).to_string());
                    for group in ["cgroup mount", "cgroup mount/leaf"] {
                        fixture.write(
                            &format!("{group}/memory.current"),
                            &(ceiling - MEMORY_HEADROOM_BYTES).to_string(),
                        );
                    }
                    for _ in 0..UNLIMITED_REFRESH_SAMPLES {
                        governor.sampler.as_mut().unwrap().sample();
                    }
                    assert_eq!(
                        resources.signal.scope.load(Ordering::Relaxed),
                        AccountingScope::Cgroup as u8
                    );
                    assert!(
                        resources.memory_pressure(),
                        "{budget:?} {deferred} {finite_child}"
                    );
                    for limit in [ceiling / 2, ceiling * 2] {
                        fixture.write("cgroup mount/memory.max", &limit.to_string());
                        let stop = limit.min(ceiling) - MEMORY_HEADROOM_BYTES;
                        for (usage, pressure, rebuild) in [
                            (stop, true, false),
                            (stop - 1, false, false),
                            (stop - MEMORY_RESUME_MARGIN_BYTES, false, false),
                            (stop - MEMORY_RESUME_MARGIN_BYTES - 1, false, true),
                        ] {
                            for group in ["cgroup mount", "cgroup mount/leaf"] {
                                fixture
                                    .write(&format!("{group}/memory.current"), &usage.to_string());
                            }
                            governor.sampler.as_mut().unwrap().sample();
                            assert_eq!(resources.memory_pressure(), pressure, "{budget:?} {usage}");
                            assert_eq!(resources.can_rebuild(), rebuild, "{budget:?} {usage}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn clean_active_file_cache_is_reclaimable_but_dirty_and_writeback_are_charged() {
        let fixture = Fixture::new();
        fixture.group("group", "1000", "1000", "0");
        let mut group = CgroupAccounting::open(&fixture.0.join("group")).unwrap();
        fixture.write(
            "group/memory.stat",
            "file_writeback 0\nactive_file 900\nfile_dirty 0\ninactive_file 0\nanon 100\n",
        );
        assert!(!group.pressured().unwrap());
        fixture.write(
            "group/memory.stat",
            "active_file 900\ninactive_file 0\nfile_dirty 500\nfile_writeback 400\n",
        );
        assert!(group.pressured().unwrap());
        fixture.write(
            "group/memory.stat",
            "active_file 400\ninactive_file 500\nfile_dirty 901\nfile_writeback 1\n",
        );
        assert!(group.pressured().unwrap());
        fixture.write(
            "group/memory.stat",
            "active_file 0\ninactive_file 0\nfile_dirty 0\nfile_writeback 0\nanon 1000\n",
        );
        assert!(group.pressured().unwrap());
    }

    #[test]
    fn headroom_boundary_reads_stat_only_at_threshold_and_invalid_stat_uses_raw_current() {
        let fixture = Fixture::new();
        fixture.group("group", "1000", "999", "0");
        std::fs::remove_file(fixture.0.join("group/memory.stat")).unwrap();
        let mut group = CgroupAccounting::open(&fixture.0.join("group")).unwrap();
        assert!(!group.pressured().unwrap());
        fixture.write("group/memory.current", "1000");
        assert_eq!(
            group.pressured().unwrap_err().kind(),
            io::ErrorKind::NotFound
        );
        for text in [
            "active_file 0\ninactive_file 0\nfile_dirty 0\nfile_writeback 0\n",
            "",
            "active_file 999",
            "active_file bad\ninactive_file 0\nfile_dirty 0\nfile_writeback 0\n",
            "active_file 1\nactive_file 2\ninactive_file 0\nfile_dirty 0\nfile_writeback 0\n",
            "active_file 18446744073709551615\ninactive_file 1\nfile_dirty 0\nfile_writeback 0\n",
            "active_file 999 extra\ninactive_file 0\nfile_dirty 0\nfile_writeback 0\n",
        ] {
            fixture.write("group/memory.stat", text);
            assert!(group.pressured().unwrap(), "{text}");
        }
        fixture.write("group/memory.stat", &"x".repeat(ACCOUNTING_BUFFER_BYTES));
        assert!(group.pressured().unwrap());
        fixture.write("group/memory.max", "1");
        fixture.write("group/memory.current", "0");
        fixture.write(
            "group/memory.stat",
            "active_file 0\ninactive_file 0\nfile_dirty 0\nfile_writeback 0\n",
        );
        assert!(group.pressured().unwrap());
    }

    #[test]
    fn finite_limit_without_swap_accounting_is_retained() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount/leaf", "1000", "999", "0");
        std::fs::remove_file(fixture.0.join("cgroup mount/leaf/memory.swap.current")).unwrap();
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
        assert!(!accounting.pressured().unwrap());
        fixture.write("cgroup mount/leaf/memory.current", "1000");
        assert!(accounting.pressured().unwrap());
    }

    #[test]
    fn ancestor_sibling_cache_is_reclaimable_but_sibling_anon_stops_leaf() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount/leaf", "1000", "100", "0");
        fixture.group("cgroup mount", "1000", "1200", "0");
        fixture.write(
            "cgroup mount/memory.stat",
            "inactive_file 50\nfile_dirty 0\nfile_writeback 0\nactive_file 1000\n",
        );
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert!(!accounting.pressured().unwrap());
        fixture.write(
            "cgroup mount/memory.stat",
            "active_file 0\ninactive_file 0\nfile_dirty 0\nfile_writeback 0\nanon 1200\n",
        );
        assert!(accounting.pressured().unwrap());
        fixture.write("cgroup mount/memory.current", "999");
        assert!(!accounting.pressured().unwrap());
    }

    #[test]
    fn shared_finite_parent_stops_at_its_own_limit_and_owned_cgroup_at_the_ceiling() {
        for budget in [
            CompetitionMemoryBudget::Ordinary,
            CompetitionMemoryBudget::Parallel,
        ] {
            let ceiling = budget.ceiling_bytes();
            let parent = 300_000_000_000u64;
            let fixture = Fixture::new();
            fixture.mount("/namespace", "/namespace/leaf");
            fixture.group("cgroup mount", "max", "200000000000", "0");
            fixture.write("cgroup mount/memory.max", &parent.to_string());
            fixture.group("cgroup mount/leaf", "max", "1000000000", "0");
            let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
            assert_eq!(accounting.scope(), AccountingScope::Cgroup);
            let mut sample = || {
                accounting
                    .sampled_pressure_with_headroom(MEMORY_HEADROOM_BYTES, ceiling)
                    .unwrap()
            };
            assert_eq!(sample(), 0, "{budget:?}");
            for (group, stop) in [("cgroup mount", parent), ("cgroup mount/leaf", ceiling)] {
                let stop = stop - MEMORY_HEADROOM_BYTES;
                for (usage, pressure) in [
                    (stop, PRESSURE | RESUME_PRESSURE),
                    (stop - 1, RESUME_PRESSURE),
                    (stop - MEMORY_RESUME_MARGIN_BYTES, RESUME_PRESSURE),
                    (stop - MEMORY_RESUME_MARGIN_BYTES - 1, 0),
                ] {
                    fixture.write(&format!("{group}/memory.current"), &usage.to_string());
                    assert_eq!(sample(), pressure, "{budget:?} {group} {usage}");
                }
            }
        }
    }

    #[test]
    fn shared_own_cgroup_applies_the_ceiling_to_process_usage_and_keeps_its_own_limit() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        let limit = 120_000_000_000u64;
        fixture.group("cgroup mount/leaf", "max", "60000000000", "0");
        fixture.write("cgroup mount/leaf/memory.max", &limit.to_string());
        fixture.write("proc/status", "VmRSS: 1000000 kB\nVmSwap: 0 kB\n");
        let many = (1..=40).map(|pid| format!("{pid}\n")).collect::<String>();
        for procs in [Some("1\n2\n"), Some(""), Some(many.as_str()), None] {
            match procs {
                Some(procs) => fixture.write("cgroup mount/leaf/cgroup.procs", procs),
                None => {
                    std::fs::remove_file(fixture.0.join("cgroup mount/leaf/cgroup.procs")).unwrap()
                }
            }
            let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
            assert_eq!(accounting.scope(), AccountingScope::Cgroup);
            assert_eq!(accounting.sampled_pressure().unwrap(), 0, "{procs:?}");
            let stop_kib = (COMPETITION_MEMORY_BYTES - MEMORY_HEADROOM_BYTES) / 1024;
            for (swap_kib, pressure) in [(1, PRESSURE | RESUME_PRESSURE), (0, RESUME_PRESSURE)] {
                fixture.write(
                    "proc/status",
                    &format!("VmRSS: {} kB\nVmSwap: {swap_kib} kB\n", stop_kib - 1),
                );
                assert_eq!(
                    accounting.sampled_pressure().unwrap(),
                    pressure,
                    "{procs:?}"
                );
            }
            fixture.write("proc/status", "VmRSS: 1000000 kB\nVmSwap: 0 kB\n");
            fixture.write(
                "cgroup mount/leaf/memory.current",
                &(limit - MEMORY_HEADROOM_BYTES).to_string(),
            );
            assert!(accounting.pressured().unwrap(), "{procs:?}");
            fixture.write("cgroup mount/leaf/memory.current", "60000000000");
        }
    }

    #[test]
    fn ancestor_limit_removed_after_discovery_ignores_its_usage_above_the_ceiling() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount", "max", "60000000000", "0");
        fixture.write("cgroup mount/memory.max", "120000000000");
        fixture.group("cgroup mount/leaf", "max", "1000000000", "0");
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.sampled_pressure().unwrap(), 0);
        fixture.write("cgroup mount/memory.max", "max");
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
        assert_eq!(accounting.sampled_pressure().unwrap(), 0);
        fixture.write(
            "cgroup mount/leaf/memory.current",
            &(COMPETITION_MEMORY_BYTES - MEMORY_HEADROOM_BYTES).to_string(),
        );
        assert!(accounting.pressured().unwrap());
    }

    #[test]
    fn shared_own_cgroup_without_process_status_stops_after_repeated_errors() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount/leaf", "max", "1000000000", "0");
        fixture.write("cgroup mount/leaf/memory.max", "120000000000");
        fixture.write("cgroup mount/leaf/cgroup.procs", "1\n2\n");
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
        assert!(accounting.pressured().is_err());
        let mut governor = MemoryGovernor::with_sampler(accounting.scope(), move || {
            (accounting.sampled_pressure(), accounting.scope())
        });
        let resources = governor.resources();
        for expected in [false, false, true] {
            governor.sampler.as_mut().unwrap().sample();
            assert_eq!(resources.memory_pressure(), expected);
        }
    }

    #[test]
    fn long_process_status_is_read_whole_on_the_shared_path() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount/leaf", "max", "1000000000", "0");
        fixture.write("cgroup mount/leaf/memory.max", "120000000000");
        fixture.write("cgroup mount/leaf/cgroup.procs", "1\n2\n");
        let groups = (0..2 * ACCOUNTING_BUFFER_BYTES)
            .map(|group| format!(" {group}"))
            .collect::<String>();
        let status = |rss_kib: u64| format!("Groups:{groups}\nVmRSS: {rss_kib} kB\nVmSwap: 0 kB\n");
        let stop_kib = (COMPETITION_MEMORY_BYTES - MEMORY_HEADROOM_BYTES) / 1024;
        fixture.write("proc/status", &status(stop_kib - 1));
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.sampled_pressure().unwrap(), RESUME_PRESSURE);
        fixture.write("proc/status", &status(stop_kib));
        assert_eq!(
            accounting.sampled_pressure().unwrap(),
            PRESSURE | RESUME_PRESSURE
        );
        fixture.write("proc/status", &format!("Groups:{groups}\nVmRSS: 1 kB\n"));
        assert!(accounting.pressured().is_err());
    }

    #[test]
    #[cfg(unix)]
    fn unreadable_process_status_does_not_fail_cgroup_discovery() {
        use std::os::unix::fs::PermissionsExt;
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount/leaf", "1000", "999", "0");
        fixture.write("proc/status", "VmRSS: 1 kB\nVmSwap: 0 kB\n");
        let status = fixture.0.join("proc/status");
        std::fs::set_permissions(&status, std::fs::Permissions::from_mode(0o000)).unwrap();
        let discovered = Accounting::discover(&fixture.0.join("proc"));
        std::fs::set_permissions(&status, std::fs::Permissions::from_mode(0o644)).unwrap();
        let mut accounting = discovered.unwrap();
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
        assert!(!accounting.pressured().unwrap());
        fixture.write("cgroup mount/leaf/memory.current", "1000");
        assert!(accounting.pressured().unwrap());
    }

    #[test]
    fn finite_ancestors_without_own_cgroup_apply_the_ceiling_to_process_usage() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount", "max", "60000000000", "0");
        fixture.write("cgroup mount/memory.max", "120000000000");
        fixture.write("proc/status", "VmRSS: 1000000 kB\nVmSwap: 0 kB\n");
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
        assert!(!accounting.pressured().unwrap());
        let stop_kib = (COMPETITION_MEMORY_BYTES - MEMORY_HEADROOM_BYTES) / 1024;
        fixture.write(
            "proc/status",
            &format!("VmRSS: {stop_kib} kB\nVmSwap: 0 kB\n"),
        );
        assert!(accounting.pressured().unwrap());
    }

    #[test]
    fn shared_own_cgroup_keeps_process_usage_after_late_or_deferred_activation() {
        for (deferred, late) in [(false, true), (true, true), (true, false)] {
            let fixture = Fixture::new();
            fixture.mount("/namespace", "/namespace/leaf");
            fixture.group("cgroup mount", "max", "60000000000", "0");
            fixture.group("cgroup mount/leaf", "max", "1000000000", "0");
            fixture.write("cgroup mount/leaf/cgroup.procs", "1\n2\n");
            fixture.write("proc/status", "VmRSS: 1000000 kB\nVmSwap: 0 kB\n");
            if !late {
                fixture.write("cgroup mount/memory.max", "120000000000");
            }
            let mut accounting = if deferred {
                Accounting::prepare(&fixture.0.join("proc"))
            } else {
                Accounting::discover(&fixture.0.join("proc"))
            }
            .unwrap();
            assert!(!accounting.pressured().unwrap());
            if late {
                fixture.write("cgroup mount/memory.max", "120000000000");
                for _ in 0..UNLIMITED_REFRESH_SAMPLES {
                    assert!(!accounting.pressured().unwrap());
                }
            }
            assert_eq!(accounting.scope(), AccountingScope::Cgroup);
            let stop_kib = (COMPETITION_MEMORY_BYTES - MEMORY_HEADROOM_BYTES) / 1024;
            fixture.write(
                "proc/status",
                &format!("VmRSS: {stop_kib} kB\nVmSwap: 0 kB\n"),
            );
            assert!(accounting.pressured().unwrap(), "{deferred} {late}");
        }
    }

    #[test]
    fn unlimited_parent_is_ignored_and_owned_finite_cgroup_stops_at_the_ceiling() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount", "max", "200000000000", "0");
        fixture.group("cgroup mount/leaf", "max", "1000000000", "0");
        fixture.write("cgroup mount/leaf/memory.max", "40000000000");
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
        assert!(!accounting.pressured().unwrap());
        let stop = COMPETITION_MEMORY_BYTES - MEMORY_HEADROOM_BYTES;
        fixture.write("cgroup mount/leaf/memory.current", &stop.to_string());
        assert!(accounting.pressured().unwrap());
        fixture.write("cgroup mount/leaf/memory.current", &(stop - 1).to_string());
        assert!(!accounting.pressured().unwrap());
    }

    #[test]
    fn sample_errors_preserve_previous_level_until_three_consecutive_failures() {
        use std::collections::VecDeque;
        let mut readings = VecDeque::from([
            Ok(false),
            Err(invalid_accounting()),
            Err(invalid_accounting()),
            Ok(false),
            Err(invalid_accounting()),
            Err(invalid_accounting()),
            Err(invalid_accounting()),
            Err(invalid_accounting()),
            Ok(false),
            Ok(true),
            Err(invalid_accounting()),
            Ok(false),
        ]);
        let mut governor =
            MemoryGovernor::with_main_thread_pressure_reader(AccountingScope::Cgroup, move || {
                readings.pop_front().unwrap()
            });
        let resources = governor.resources();
        for expected in [
            false, false, false, false, false, false, true, true, false, true, true, false,
        ] {
            governor.sampler.as_mut().unwrap().sample();
            assert_eq!(resources.memory_pressure(), expected);
        }
    }

    #[test]
    fn reader_panic_clears_finite_scope_stops_sampling_and_keeps_process_only_pressure() {
        for scope in [AccountingScope::Cgroup, AccountingScope::ProcessOnly] {
            let reads = Arc::new(AtomicUsize::new(0));
            let governor = MemoryGovernor::with_main_thread_pressure_reader(scope, {
                let reads = reads.clone();
                move || {
                    reads.fetch_add(1, Ordering::Relaxed);
                    panic!("reader");
                }
            });
            let resources = governor.resources();
            resources.signal.level.store(PRESSURE, Ordering::Relaxed);
            let mut governor = governor;
            let mut sampler = governor.sampler.take().unwrap();
            sampler.run(|| reads.load(Ordering::Relaxed) != 0);
            assert_eq!(reads.load(Ordering::Relaxed), 1);
            assert_eq!(
                resources.memory_pressure(),
                scope == AccountingScope::ProcessOnly
            );
        }
    }

    #[test]
    fn unlimited_or_unavailable_cgroup_uses_labeled_process_accounting() {
        let fixture = Fixture::new();
        fixture.mount("/", "/leaf");
        fixture.group("cgroup mount", "max", "100", "0");
        fixture.group("cgroup mount/leaf", "max", "100", "0");
        fixture.write(
            "proc/status",
            "Name: axiom-smt\nVmSize: 99 kB\nVmSwap: 3 kB\nVmRSS:\t42 kB\nRssAnon: 7 kB\n",
        );
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::ProcessOnly);
        assert!(!accounting.pressured().unwrap());
        if let Accounting::Watching { status: file, .. } = &mut accounting {
            assert_eq!(process_usage(file).unwrap(), 45 * 1024);
        }
        fixture.write("proc/cgroup", "0::/../outside\n");
        assert_eq!(
            Accounting::discover(&fixture.0.join("proc"))
                .unwrap()
                .scope(),
            AccountingScope::ProcessOnly
        );
        fixture.write("proc/status", "VmRSS: 29296875 kB\nVmSwap: 0 kB\n");
        assert!(accounting.pressured().unwrap());
    }

    #[test]
    fn invalid_accounting_never_reports_clear() {
        let fixture = Fixture::new();
        assert!(MemoryGovernor::from_proc(&fixture.0.join("proc")).is_err());
        for text in [
            "",
            "VmRSS: 1 kB\n",
            "VmRSS: 1 MB\nVmSwap: 0 kB\n",
            "VmRSS: -1 kB\nVmSwap: 0 kB\n",
            "VmRSS: 18446744073709551615 kB\nVmSwap: 0 kB\n",
            "VmRSS: 1 kB\nVmRSS: 1 kB\nVmSwap: 0 kB\n",
            "VmRSS: 1 kB\nVmSwap: 0 kB\nVmSwap: 0 kB\n",
            "VmSwap: 0 kB\n",
            "VmRSS: +1 kB\nVmSwap: 0 kB\n",
            "VmRSS: 1 kB extra\nVmSwap: 0 kB\n",
            "VmRSS: 1 kB\nVmSwap: 0 kB",
            "VmRSS: 1 kB\nVmSwap: 18014398509481983 kB\n",
            "VmRSS: 1 kB\nVmSwap: 18446744073709551616 kB\n",
            "Rss: 1 kB\nSwap: 0 kB\n",
        ] {
            fixture.write("proc/status", text);
            assert!(
                MemoryGovernor::from_proc(&fixture.0.join("proc")).is_err(),
                "{text}"
            );
        }
        std::fs::write(
            fixture.0.join("proc/status"),
            b"VmRSS: 1 kB\nVmSwap: 0 kB\n\xff",
        )
        .unwrap();
        assert!(MemoryGovernor::from_proc(&fixture.0.join("proc")).is_err());
        fixture.write("proc/status", &"x".repeat(ACCOUNTING_BUFFER_BYTES));
        assert!(MemoryGovernor::from_proc(&fixture.0.join("proc")).is_err());
        fixture.group("group", "1000", "18446744073709551615", "1");
        let mut group = CgroupAccounting::open(&fixture.0.join("group")).unwrap();
        assert!(group.pressured().is_err());
        fixture.write("group/memory.current", "1");
        fixture.write("group/memory.max", "broken");
        assert!(group.pressured().is_err());
        assert!(
            MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, || Err(
                invalid_accounting()
            ))
            .is_err()
        );
    }

    #[test]
    fn process_status_rereads_retained_descriptor_and_late_invalid_input_sets_pressure() {
        let fixture = Fixture::new();
        fixture.write("proc/status", "VmRSS: 0 kB\nVmSwap: 0 kB\n");
        let mut accounting = Accounting::prepare(&fixture.0.join("proc")).unwrap();
        assert!(!accounting.pressured().unwrap());
        std::fs::rename(fixture.0.join("proc/status"), fixture.0.join("status")).unwrap();
        fixture.write("proc/status", "VmRSS: 0 kB\nVmSwap: 0 kB\n");
        fixture.write("status", "VmRSS: 29296874 kB\nVmSwap: 1 kB\n");
        assert!(accounting.pressured().unwrap());
        fixture.write("status", "VmRSS: 0 kB\nVmSwap: 0 kB\n");
        assert!(!accounting.pressured().unwrap());
        let mut governor = MemoryGovernor::with_sampler(accounting.scope(), move || {
            (accounting.sampled_pressure(), accounting.scope())
        });
        let resources = governor.resources();
        fixture.write("status", "VmRSS: 0 kB\n");
        let worker = thread::spawn(move || wait_pressure(&resources, true));
        governor
            .sampler
            .as_mut()
            .unwrap()
            .run(|| worker.is_finished());
        worker.join().unwrap();
        assert_eq!(
            governor.resources().signal.scope.load(Ordering::Relaxed),
            AccountingScope::ProcessOnly as u8
        );
        assert!(governor.resources().memory_pressure());
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn process_status_samples_live_proc_descriptor_repeatedly() {
        let mut status = File::open("/proc/self/status").unwrap();
        assert!(process_usage(&mut status).unwrap() > 0);
        assert!(process_usage(&mut status).unwrap() > 0);
    }

    #[test]
    fn eager_monitor_samples_without_polls_and_reclaims_reader() {
        use std::sync::mpsc;
        let caller = thread::current().id();
        let (sent, received) = mpsc::channel();
        let governor =
            MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, move || {
                sent.send(thread::current().id()).unwrap();
                Ok(false)
            })
            .unwrap();
        assert_eq!(received.try_recv().unwrap(), caller);
        let resources = governor.resources();
        let control = CheckControl::with_runtime(&CheckLimits::default(), Some(resources.clone()));
        let worker = received.recv_timeout(Duration::from_secs(5)).unwrap();
        assert_ne!(worker, caller);
        assert_eq!(
            received.recv_timeout(Duration::from_secs(5)).unwrap(),
            worker
        );
        drop(governor);
        for sampled_on in received.try_iter() {
            assert_eq!(sampled_on, worker);
        }
        assert_eq!(
            received.recv_timeout(Duration::from_secs(5)),
            Err(mpsc::RecvTimeoutError::Disconnected)
        );
        assert!(resources.memory_pressure());
        assert_eq!(
            control.begin_step(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
    }

    #[test]
    fn main_thread_monitor_samples_without_polls_and_short_workers_skip_sampling() {
        use std::sync::mpsc;
        let caller = thread::current().id();
        let (sent, received) = mpsc::channel();
        let governor = MemoryGovernor::with_main_thread_pressure_reader(
            AccountingScope::ProcessOnly,
            move || {
                sent.send(thread::current().id()).unwrap();
                Ok(true)
            },
        );
        let resources = governor.resources();
        let worker = thread::spawn(move || {
            assert_eq!(
                received.recv_timeout(Duration::from_secs(5)).unwrap(),
                caller
            );
            wait_pressure(&resources, true);
            42
        });
        assert_eq!(governor.monitor_worker(worker).unwrap(), 42);
        let reads = Arc::new(AtomicUsize::new(0));
        let governor =
            MemoryGovernor::with_main_thread_pressure_reader(AccountingScope::ProcessOnly, {
                let reads = reads.clone();
                move || {
                    reads.fetch_add(1, Ordering::Relaxed);
                    Ok(false)
                }
            });
        let worker = thread::spawn(|| 7);
        while !worker.is_finished() {
            thread::yield_now();
        }
        assert_eq!(governor.monitor_worker(worker).unwrap(), 7);
        assert_eq!(reads.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn main_thread_preflight_defers_reads_and_late_discovery_failure_uses_open_status() {
        let fixture = Fixture::new();
        fixture.write("proc/status", "not sampled at startup");
        let mut accounting = Accounting::prepare(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::ProcessOnly);
        std::fs::rename(fixture.0.join("proc/status"), fixture.0.join("status")).unwrap();
        fixture.write("status", "VmRSS: 29296874 kB\nVmSwap: 1 kB\n");
        assert!(accounting.pressured().unwrap());
        assert_eq!(accounting.scope(), AccountingScope::ProcessOnly);
        assert!(MemoryGovernor::from_proc_on_main_thread(
            &fixture.0.join("missing"),
            256 * 1024 * 1024,
            CompetitionMemoryBudget::Ordinary
        )
        .is_err());
        fixture.mount("/namespace", "/namespace/leaf");
        fixture.group("cgroup mount/leaf", "800", "700", "100");
        let mut accounting = Accounting::prepare(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
        assert!(accounting.pressured().unwrap());
        fixture.write("proc/status", "VmRSS: 1 kB\nVmSwap: 0 kB\n");
        let mut accounting = Accounting::prepare(&fixture.0.join("proc")).unwrap();
        assert_eq!(accounting.scope(), AccountingScope::ProcessOnly);
        assert!(accounting.pressured().unwrap());
        assert_eq!(accounting.scope(), AccountingScope::Cgroup);
    }

    #[test]
    fn sampler_panic_sets_pressure_and_waits_for_worker_even_with_panicking_payload_drop() {
        struct BadPayload;
        impl Drop for BadPayload {
            fn drop(&mut self) {
                panic!("payload drop");
            }
        }
        let governor =
            MemoryGovernor::with_main_thread_pressure_reader(AccountingScope::ProcessOnly, || {
                std::panic::panic_any(BadPayload)
            });
        let resources = governor.resources();
        let worker = thread::spawn(move || {
            wait_pressure(&resources, true);
            thread::sleep(SAMPLE_INTERVAL * 2);
            42
        });
        assert_eq!(governor.monitor_worker(worker).unwrap(), 42);
    }

    #[test]
    fn memory_priority_and_counter_stops_follow_the_same_poll() {
        use crate::query::CancellationToken;
        let governor =
            MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, || Ok(true))
                .unwrap();
        let cancellation = CancellationToken::new();
        cancellation.cancel();
        let limits = CheckLimits {
            cancellation: Some(cancellation),
            timeout: Some(Duration::ZERO),
        };
        let cancelled = CheckControl::with_runtime(&limits, Some(governor.resources()));
        assert_eq!(cancelled.begin_step(), Err(StopReason::Cancelled));
        let limits = CheckLimits {
            cancellation: None,
            timeout: Some(Duration::ZERO),
        };
        let timed = CheckControl::with_runtime(&limits, Some(governor.resources()));
        assert_eq!(timed.consume_conflict(), Err(StopReason::TimedOut));
        let memory =
            CheckControl::with_runtime(&CheckLimits::default(), Some(governor.resources()));
        let stopped = Err(StopReason::ResourceExhausted(ResourceKind::Memory));
        assert_eq!(memory.begin_step(), stopped);
        assert_eq!(memory.consume_conflict(), stopped);
        let unmonitored = CheckControl::new(&CheckLimits::default());
        assert_eq!(unmonitored.poll(), Ok(()));
        assert_eq!(unmonitored.exhaust(ResourceKind::Memory), stopped);
        assert_eq!(unmonitored.begin_step(), stopped);
    }

    #[test]
    fn larger_worker_stack_reserves_stop_and_recapture_space_in_both_scopes() {
        let stack_size = 512 * 1024 * 1024;
        let headroom = stack_size as u64 + MEMORY_NON_SOLVER_HEADROOM_BYTES;
        for budget in [
            CompetitionMemoryBudget::Ordinary,
            CompetitionMemoryBudget::Parallel,
        ] {
            for scope in [AccountingScope::Cgroup, AccountingScope::ProcessOnly] {
                let fixture = Fixture::new();
                if scope == AccountingScope::Cgroup {
                    fixture.mount("/namespace", "/namespace/leaf");
                    fixture.group("cgroup mount/leaf", "max", "0", "0");
                }
                fixture.write("proc/status", "VmRSS: 0 kB\nVmSwap: 0 kB\n");
                let mut governor = MemoryGovernor::from_proc_on_main_thread(
                    &fixture.0.join("proc"),
                    stack_size,
                    budget,
                )
                .unwrap();
                let resources = governor.resources();
                let ceilings = if scope == AccountingScope::Cgroup {
                    vec![2 * 1024 * 1024 * 1024u64, budget.ceiling_bytes(), u64::MAX]
                } else {
                    vec![budget.ceiling_bytes()]
                };
                for ceiling in ceilings {
                    if scope == AccountingScope::Cgroup {
                        fixture.write("cgroup mount/leaf/memory.max", &ceiling.to_string());
                    }
                    let stop = ceiling.min(budget.ceiling_bytes()) - headroom;
                    let resume = stop - MEMORY_RESUME_MARGIN_BYTES;
                    for (usage, pressure, rebuild) in [
                        (stop, true, false),
                        (stop - 1024, false, false),
                        (resume, false, false),
                        (resume - 1024, false, true),
                    ] {
                        if scope == AccountingScope::Cgroup {
                            fixture.write("cgroup mount/leaf/memory.current", &usage.to_string());
                        } else {
                            fixture.write(
                                "proc/status",
                                &format!("VmRSS: {} kB\nVmSwap: 0 kB\n", usage / 1024),
                            );
                        }
                        governor.sampler.as_mut().unwrap().sample();
                        assert_eq!(
                            resources.memory_pressure(),
                            pressure,
                            "{budget:?} {scope:?} {usage}"
                        );
                        assert_eq!(
                            resources.can_rebuild(),
                            rebuild,
                            "{budget:?} {scope:?} {usage}"
                        );
                    }
                    assert_eq!(resources.signal.scope.load(Ordering::Relaxed), scope as u8);
                }
            }
        }
    }

    #[test]
    fn parallel_ceiling_allows_usage_above_ordinary_budget_in_both_scopes() {
        for scope in [AccountingScope::Cgroup, AccountingScope::ProcessOnly] {
            let fixture = Fixture::new();
            fixture.write("proc/status", "VmRSS: 29296875 kB\nVmSwap: 0 kB\n");
            if scope == AccountingScope::Cgroup {
                fixture.mount("/namespace", "/namespace/leaf");
                fixture.group(
                    "cgroup mount/leaf",
                    "max",
                    &COMPETITION_MEMORY_BYTES.to_string(),
                    "0",
                );
                fixture.write(
                    "cgroup mount/leaf/memory.max",
                    &PARALLEL_MEMORY_BYTES.to_string(),
                );
            }
            for budget in [
                CompetitionMemoryBudget::Ordinary,
                CompetitionMemoryBudget::Parallel,
            ] {
                let mut governor = MemoryGovernor::from_proc_on_main_thread(
                    &fixture.0.join("proc"),
                    256 * 1024 * 1024,
                    budget,
                )
                .unwrap();
                governor.sampler.as_mut().unwrap().sample();
                assert_eq!(
                    governor.resources().memory_pressure(),
                    budget == CompetitionMemoryBudget::Ordinary
                );
                assert_eq!(
                    governor.resources().can_rebuild(),
                    budget == CompetitionMemoryBudget::Parallel
                );
            }
        }
    }

    #[test]
    fn ordinary_budget_memout_at_reduced_ceiling_in_subprocess() {
        reduced_ceiling_subprocess(
            "ordinary_budget_memout_at_reduced_ceiling_in_subprocess",
            CompetitionMemoryBudget::Ordinary,
        );
    }

    #[test]
    fn parallel_budget_memout_at_reduced_ceiling_in_subprocess() {
        reduced_ceiling_subprocess(
            "parallel_budget_memout_at_reduced_ceiling_in_subprocess",
            CompetitionMemoryBudget::Parallel,
        );
    }

    fn reduced_ceiling_subprocess(test: &str, budget: CompetitionMemoryBudget) {
        if std::env::var_os("AXIOM_REDUCED_CEILING_CHILD").is_some() {
            for main_thread in [false, true] {
                let fixture = Fixture::new();
                fixture.mount("/namespace", "/namespace/leaf");
                fixture.group("cgroup mount/leaf", "max", "0", "0");
                let ceiling = 1024 * 1024 * 1024u64;
                let stack_size = 256 * 1024 * 1024;
                let reserve = stack_size as u64 + MEMORY_NON_SOLVER_HEADROOM_BYTES;
                fixture.write("cgroup mount/leaf/memory.max", &ceiling.to_string());
                fixture.write(
                    "cgroup mount/leaf/memory.current",
                    &(ceiling - reserve - 1).to_string(),
                );
                let governor = if main_thread {
                    MemoryGovernor::from_proc_on_main_thread(
                        &fixture.0.join("proc"),
                        stack_size,
                        budget,
                    )
                    .unwrap()
                } else {
                    let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
                    MemoryGovernor::with_pressure_reader(AccountingScope::Cgroup, move || {
                        accounting.pressured_with_headroom(reserve, budget.ceiling_bytes())
                    })
                    .unwrap()
                };
                let resources = governor.resources();
                assert!(!resources.memory_pressure());
                let worker = thread::spawn(move || {
                    let mut session =
                        Session::try_with_runtime(SessionConfig::default(), resources.clone())
                            .unwrap();
                    assert_eq!(
                        session.check(&[], CheckLimits::default()).unwrap(),
                        CheckStatus::Sat
                    );
                    fixture.write(
                        "cgroup mount/leaf/memory.current",
                        &(ceiling - reserve).to_string(),
                    );
                    wait_pressure(&resources, true);
                    let stopped = CheckStatus::Unknown(UnknownReason::Stopped(
                        StopReason::ResourceExhausted(ResourceKind::Memory),
                    ));
                    assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), stopped);
                    assert!(session.current_model_handle().is_none());
                    session.reset().unwrap();
                    assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), stopped);
                    fixture.write(
                        "cgroup mount/leaf/memory.current",
                        &(ceiling - reserve - MEMORY_RESUME_MARGIN_BYTES - 1).to_string(),
                    );
                    wait_pressure(&resources, false);
                    assert_eq!(
                        session.check(&[], CheckLimits::default()).unwrap(),
                        CheckStatus::Sat
                    );
                });
                governor.monitor_worker(worker).unwrap();
            }
            calibrate_reduced_process_ceiling(budget);
            return;
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                &format!("__runtime::tests::{test}"),
                "--nocapture",
            ])
            .env("AXIOM_REDUCED_CEILING_CHILD", "1")
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        assert!(String::from_utf8(output.stdout)
            .unwrap()
            .contains("1 passed; 0 failed"));
    }

    #[cfg(target_os = "linux")]
    fn calibrate_reduced_process_ceiling(budget: CompetitionMemoryBudget) {
        let ceiling = budget.ceiling_bytes().min(512 * 1024 * 1024);
        let reserve = MEMORY_HEADROOM_BYTES;
        let mut accounting = Accounting::Process(File::open("/proc/self/status").unwrap());
        let governor = MemoryGovernor::with_main_thread_pressure_reader(
            AccountingScope::ProcessOnly,
            move || accounting.pressured_with_headroom(reserve, ceiling),
        );
        let resources = governor.resources();
        let worker = thread::Builder::new().stack_size(256 * 1024 * 1024).spawn(move || {
            let mut allocations = Vec::new();
            let mut status = File::open("/proc/self/status").unwrap();
            let deadline = Instant::now() + Duration::from_secs(5);
            while !resources.memory_pressure() {
                assert!(Instant::now() < deadline);
                allocations.push(vec![1u8; 1024 * 1024]);
                assert!(process_usage(&mut status).unwrap() < ceiling);
                thread::sleep(Duration::from_millis(1));
            }
            let usage = process_usage(&mut status).unwrap();
            let overshoot = usage.saturating_sub(ceiling - reserve);
            assert!(overshoot < MEMORY_NON_SOLVER_HEADROOM_BYTES);
            let mut session = Session::try_with_runtime(SessionConfig::default(), resources).unwrap();
            assert_eq!(session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(ResourceKind::Memory))));
            assert!(session.current_model_handle().is_none());
            assert!(process_usage(&mut status).unwrap() < ceiling);
            println!("{budget:?}: ceiling={ceiling}, reserve={reserve}, stop_usage={usage}, overshoot={overshoot}, allocations={}", allocations.len());
            std::hint::black_box(allocations);
        }).unwrap();
        governor.monitor_worker(worker).unwrap();
    }

    #[cfg(not(target_os = "linux"))]
    fn calibrate_reduced_process_ceiling(_: CompetitionMemoryBudget) {}

    #[test]
    fn resume_margin_gates_exact_recapture_without_stopping_fresh_search() {
        let fixture = Fixture::new();
        fixture.mount("/namespace", "/namespace/leaf");
        let ceiling = 1024 * 1024 * 1024u64;
        fixture.group("cgroup mount/leaf", "max", "0", "0");
        fixture.write("cgroup mount/leaf/memory.max", &ceiling.to_string());
        let watermark = ceiling - MEMORY_HEADROOM_BYTES;
        fixture.write("cgroup mount/leaf/memory.current", &watermark.to_string());
        let mut accounting = Accounting::discover(&fixture.0.join("proc")).unwrap();
        let mut governor = MemoryGovernor::with_sampler(AccountingScope::Cgroup, move || {
            (accounting.sampled_pressure(), accounting.scope())
        });
        let resources = governor.resources();
        governor.sampler.as_mut().unwrap().sample();
        let mut session =
            Session::try_with_runtime(SessionConfig::default(), resources.clone()).unwrap();
        let stopped = CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory,
        )));
        assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), stopped);
        fixture.write(
            "cgroup mount/leaf/memory.current",
            &(watermark - 1).to_string(),
        );
        governor.sampler.as_mut().unwrap().sample();
        assert!(!resources.memory_pressure());
        assert!(!resources.can_rebuild());
        assert_eq!(
            CheckControl::with_runtime(&CheckLimits::default(), Some(resources.clone())).poll(),
            Ok(())
        );
        assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), stopped);
        assert!(session.competition_memory_rebuild_failed());
        fixture.write(
            "cgroup mount/leaf/memory.current",
            &(watermark - MEMORY_RESUME_MARGIN_BYTES - 1).to_string(),
        );
        governor.sampler.as_mut().unwrap().sample();
        assert!(resources.can_rebuild());
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
        assert!(!session.competition_memory_rebuild_failed());
    }

    #[test]
    fn shared_governor_stops_sessions_survives_reset_and_recovers() {
        let mut configs = vec![SessionConfig::default()];
        if cfg!(feature = "proofs") {
            configs.push(SessionConfig {
                proof_mode: ProofMode::Enabled,
                ..SessionConfig::default()
            });
        }
        for config in configs {
            let state = Arc::new(AtomicU8::new(0));
            let governor = MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, {
                let state = state.clone();
                move || match state.load(Ordering::Relaxed) {
                    0 => Ok(false),
                    1 => Ok(true),
                    _ => Err(invalid_accounting()),
                }
            })
            .unwrap();
            let resources = governor.resources();
            let mut first = Session::try_with_runtime(config, resources.clone()).unwrap();
            let mut second = Session::try_with_runtime(config, resources.clone()).unwrap();
            let independent =
                MemoryGovernor::with_pressure_reader(AccountingScope::ProcessOnly, || Ok(false))
                    .unwrap();
            let mut third = Session::try_with_runtime(config, independent.resources()).unwrap();
            assert_eq!(
                first.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            let before_pressure =
                CheckControl::with_runtime(&CheckLimits::default(), Some(resources.clone()));
            state.store(1, Ordering::Relaxed);
            wait_pressure(&resources, true);
            assert_eq!(
                before_pressure.poll(),
                Err(StopReason::ResourceExhausted(ResourceKind::Memory))
            );
            let stopped = CheckStatus::Unknown(UnknownReason::Stopped(
                StopReason::ResourceExhausted(ResourceKind::Memory),
            ));
            for session in [&mut first, &mut second] {
                assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), stopped);
                assert!(session.current_model_handle().is_none());
                assert!(!session.is_unusable());
                session.reset().unwrap();
                assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), stopped);
                session.reset_with_config(config).unwrap();
                assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), stopped);
                session.reset_assertions().unwrap();
                assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), stopped);
            }
            assert_eq!(
                third.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            state.store(0, Ordering::Relaxed);
            wait_pressure(&resources, false);
            assert_eq!(
                before_pressure.poll(),
                Err(StopReason::ResourceExhausted(ResourceKind::Memory))
            );
            assert_eq!(
                first.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            assert_eq!(
                second.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            state.store(2, Ordering::Relaxed);
            wait_pressure(&resources, true);
            assert_eq!(first.check(&[], CheckLimits::default()).unwrap(), stopped);
            state.store(0, Ordering::Relaxed);
            wait_pressure(&resources, false);
            assert_eq!(
                first.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
            drop(governor);
            assert!(resources.memory_pressure());
        }
    }
}
