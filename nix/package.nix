{
  perSystem = { pkgs, lib, ... }:
    let
      package = certify: pkgs.rustPlatform.buildRustPackage {
        pname = if certify then "axiom-smt-certify" else "axiom-smt";
        version = "0.1.0";
        src = lib.fileset.toSource {
          root = ../.;
          fileset = lib.fileset.unions [
            ../Cargo.toml ../Cargo.lock ../.cargo ../crates ../tools/bench/rustc_repro.py
            ../tools/bench/bv_product.rs ../tools/bench/smtcomp_2026_divisions.json
          ];
        };
        auditable = false;
        dontStrip = true;
        NIX_NO_SELF_RPATH = "1";
        CARGO_ENCODED_RUSTFLAGS = "";
        cargoLock.lockFile = ../Cargo.lock;
        nativeBuildInputs = [ pkgs.m4 pkgs.python3 ];
        postPatch = ''
          patchShebangs tools/bench/rustc_repro.py
        '';
        buildNoDefaultFeatures = true;
        buildFeatures = lib.optional certify "certify";
        buildPhase = ''
          runHook preBuild
          unset CARGO_BUILD_TARGET
          cargo build --frozen --release --package axiom-smt --bin axiom-smt \
            --no-default-features ${lib.optionalString certify "--features certify"} \
            --jobs "$NIX_BUILD_CORES"
          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          install -Dm755 target/release/axiom-smt "$out/bin/axiom-smt"
          runHook postInstall
        '';
        doCheck = false;
        meta = {
          description = "SMT solver";
          license = lib.licenses.gpl3Only;
          mainProgram = "axiom-smt";
          platforms = [ "x86_64-linux" ];
        };
      };
      certify = package true;
    in {
      packages = {
        axiom-smt = package false;
        axiom-smt-certify = certify;
        default = certify;
      };
    };
}
