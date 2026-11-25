#[allow(
    dead_code,
    reason = "Worker-base inspection also supports isolated replay and translation tests."
)]
pub(crate) mod base;
#[allow(
    dead_code,
    reason = "The two-worker arbiter is exercised before parallel session dispatch."
)]
pub(crate) mod coordinator;
#[allow(
    dead_code,
    reason = "The lemma exchange is exercised before parallel session dispatch."
)]
pub(crate) mod exchange;
#[allow(
    dead_code,
    reason = "Worker replay and translation are exercised before parallel session dispatch."
)]
pub(crate) mod instance;
#[allow(
    dead_code,
    reason = "The scoped two-worker run is exercised before parallel session dispatch."
)]
pub(crate) mod scoped;
