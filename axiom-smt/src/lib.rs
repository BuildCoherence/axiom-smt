/// Internal CLI runtime bridge; not public API.
#[doc(hidden)]
#[path = "runtime_memory.rs"]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod __runtime;
#[allow(
    dead_code,
    reason = "Certificate schemas include rules beyond the enabled QF_UF producers."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod certify;
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod check_control;
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod command;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Unbounded certificate helpers complement the controlled proof-search entry points."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod conflict;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Congruence inspection helpers support independent proof tests."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod congruence;
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod definition;
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod elaboration;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Unbounded encoding helpers complement the controlled proof-search entry points."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod encoding;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Unbounded encoding checks complement the controlled proof-search entry points."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod encoding_check;
#[doc(hidden)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod engine;
#[allow(
    dead_code,
    reason = "Exact arithmetic supports numeric theories beyond indexed string parameters."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod exact;
#[allow(
    dead_code,
    reason = "Model inspection helpers support crate-local validation tests."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod model;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Candidate inspection helpers support independent model tests."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod model_candidate;
#[allow(
    dead_code,
    reason = "Unbounded model checks complement the controlled session entry points."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod model_eval;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Unbounded source checks complement the controlled proof-search entry points."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod original_proof_check;
#[cfg(feature = "test-panic-injection")]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod panic_injection;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Proof inspection helpers support independent terminal-certificate tests."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod proof_root;
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod query;
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod reader;
#[allow(
    dead_code,
    reason = "Dormant frozen regular-language data ahead of the regular-language operations."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod regular_language;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Kernel inspection helpers support independent certificate and retention tests."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod sat;
#[cfg(all(test, feature = "proofs"))]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
mod sat_boundary;
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod script_route;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Unbounded search and inspection helpers support independent proof tests."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod search;
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod session;
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub mod term;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Unbounded theory checks complement the controlled proof-search entry points."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod theory_check;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Unbounded clause checks complement the controlled proof-search entry points."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod theory_clause;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Unbounded theory production complements the controlled proof-search entry points."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod theory_producer;
#[cfg(feature = "proofs")]
#[allow(
    dead_code,
    reason = "Trail inspection helpers support independent theory-certificate tests."
)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
pub(crate) mod theory_trail;

#[cfg(test)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
mod checker_replay_driver;

#[cfg(test)]
#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]
mod module_guard_tests {
    const GUARD: &str = "#[cfg_attr(all(clippy, not(test)), warn(clippy::disallowed_methods))]";

    fn unguarded_modules(source: &str) -> Vec<&str> {
        let mut guarded = false;
        let mut missing = Vec::new();
        // rustfmt leaves top-level module declarations unindented.
        for line in source.lines() {
            if line.is_empty() || line.starts_with(char::is_whitespace) || line.starts_with("//") {
                continue;
            }
            if line.starts_with("#[") || line == ")]" {
                guarded |= line == GUARD;
                continue;
            }
            let item = line
                .strip_prefix("pub ")
                .or_else(|| {
                    line.strip_prefix("pub(")?
                        .split_once(") ")
                        .map(|(_, item)| item)
                })
                .unwrap_or(line);
            if let Some(declaration) = item.strip_prefix("mod ") {
                let name = declaration.split([';', '{', ' ']).next().unwrap();
                if !guarded {
                    missing.push(name);
                }
            }
            guarded = false;
        }
        missing
    }

    #[test]
    fn library_modules_have_budget_guard() {
        let missing = unguarded_modules(include_str!("lib.rs"));
        assert!(
            missing.is_empty(),
            "modules missing budget guard: {missing:?}"
        );
    }

    #[test]
    fn missing_module_guard_names_module() {
        let source = include_str!("lib.rs").replacen(GUARD, "", 1);
        assert_eq!(unguarded_modules(&source), ["__runtime"]);
        let source = format!(
            "{GUARD}\npub mod guarded;\nmod private;\npub(crate) mod restricted;\npub mod public;\n"
        );
        assert_eq!(
            unguarded_modules(&source),
            ["private", "restricted", "public"]
        );
    }
}
