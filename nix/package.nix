{
  perSystem = { pkgs, lib, ... }:
    let
      package = certify: pkgs.rustPlatform.buildRustPackage {
        pname = if certify then "axiom-smt-certify" else "axiom-smt";
        version = "0.1.0";
        src = lib.fileset.toSource {
          root = ../.;
          fileset = ../axiom-smt;
        };
        cargoRoot = "axiom-smt";
        buildAndTestSubdir = "axiom-smt";
        cargoLock.lockFile = ../axiom-smt/Cargo.lock;
        nativeBuildInputs = [ pkgs.m4 pkgs.python3 ];
        postPatch = ''
          patchShebangs axiom-smt/tools/bench/rustc_repro.py
        '';
        buildNoDefaultFeatures = true;
        buildFeatures = lib.optional certify "certify";
        cargoBuildFlags = [ "--bin" "axiom-smt" ];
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
