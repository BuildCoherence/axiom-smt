# Tiny CPC proof fixtures

These files are a separate QF_UF UNSAT example and negative controls. They are never checkpoint-028 originals or
scheduled reference inputs.

Set `AXIOM_SMT_STATE` to a writable directory; it has no default. Run
`python3 axiom-smt/tools/bench/checkpoint/provision_proof_fixtures.py --download`. The provisioner verifies the official
cvc5 1.3.2 static release archive, Ethos 0.2.4 archive and binary, and the exact 51 cvc5-1.3.2 CPC signature files
against pinned hashes. Both test executables are static and have no dynamic dependency closure. It installs under
`$AXIOM_SMT_STATE/toolchains/checkpoint-conversion`. Repeating without `--download` checks the installed artifacts.

The synthetic packet uses the repository fixture and static cvc5 binary. The checkpoint-028 packet still pins its
distinct Nix cvc5 binary, its ten dependencies and exact selected original. Both packets have no launch authorization.
Provisioning test tools does not authorize a selected-original solve or move its one-shot identity.

Preflight requires `--reviewed-driver-sha256 <SHA256>` supplied from an independent review record. The packet's
`driver_sha256` is checked against that value and the current driver bytes. Recompute and review the anchor after any
driver edit; do not derive it from the packet at invocation.

Select the installed executables before running the tests:

```sh
export AXIOM_BENCH_ETHOS="$AXIOM_SMT_STATE/toolchains/checkpoint-conversion/ethos-0.2.4/ethos"
export AXIOM_BENCH_CVC5_STATIC="$AXIOM_SMT_STATE/toolchains/checkpoint-conversion/cvc5-1.3.2-release/cvc5"
python3 -m unittest discover -s axiom-smt/tools/bench/checkpoint -p test_proof_adjudication.py
```

Alternatively, expose `ethos` and `cvc5-static` on `PATH`. Selected-original and archived-reference checks also need
their retained state artifacts; the provisioner only installs the tiny test toolchain.
