use std::collections::HashSet;
use std::sync::{Mutex, OnceLock};

pub(crate) fn inject(site: &str) {
    static FIRED: OnceLock<Mutex<HashSet<String>>> = OnceLock::new();
    if std::env::var("AXIOM_SMT_TEST_PANIC")
        .is_ok_and(|sites| sites.split(',').any(|selected| selected == site))
    {
        let first = FIRED
            .get_or_init(|| Mutex::new(HashSet::new()))
            .lock()
            .unwrap()
            .insert(site.to_owned());
        if first {
            panic!("injected {site} panic: sat unsat unknown");
        }
    }
}

#[cfg(feature = "certify")]
#[allow(
    dead_code,
    reason = "The library invokes certificate faults; the CLI shares this module."
)]
pub(crate) fn certificate_fault(site: &'static str) -> bool {
    static FIRED: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    std::env::var("AXIOM_SMT_TEST_CERTIFICATE")
        .is_ok_and(|sites| sites.split(',').any(|selected| selected == site))
        && FIRED
            .get_or_init(|| Mutex::new(HashSet::new()))
            .lock()
            .unwrap()
            .insert(site)
}

/// Whether the datatype engine corrupts its SAT model before the independent evaluation, once
/// per process.
#[allow(
    dead_code,
    reason = "The library invokes the datatype model fault; the CLI shares this module."
)]
pub(crate) fn datatype_model_fault() -> bool {
    static FIRED: OnceLock<Mutex<bool>> = OnceLock::new();
    std::env::var_os("AXIOM_SMT_TEST_DATATYPE_MODEL").is_some()
        && !std::mem::replace(
            &mut *FIRED.get_or_init(|| Mutex::new(false)).lock().unwrap(),
            true,
        )
}

/// Whether an arithmetic lane raises its SAT model before the exact evaluation of the originals,
/// once per process.
#[allow(
    dead_code,
    reason = "The library invokes the arithmetic model fault; the CLI shares this module."
)]
pub(crate) fn arithmetic_model_fault() -> bool {
    static FIRED: OnceLock<Mutex<bool>> = OnceLock::new();
    std::env::var_os("AXIOM_SMT_TEST_ARITHMETIC_MODEL").is_some()
        && !std::mem::replace(
            &mut *FIRED.get_or_init(|| Mutex::new(false)).lock().unwrap(),
            true,
        )
}

#[allow(
    dead_code,
    reason = "Only non-certify builds' pop invalidation invokes the retain hook; certify+injection builds have no caller."
)]
pub(crate) fn retain_unsat_depth(site: &'static str) -> bool {
    std::env::var("AXIOM_SMT_TEST_STALE_UNSAT_DEPTH")
        .is_ok_and(|sites| sites.split(',').any(|selected| selected == site))
}
