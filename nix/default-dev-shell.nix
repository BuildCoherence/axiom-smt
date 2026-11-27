{
  perSystem = { config, lib, pkgs, ... }:
    let
      python = pkgs.python3.withPackages (ps: [ ps.sympy ]);
      benchPython = pkgs.python3.withPackages (ps: [
        ps.sympy
        (ps.toPythonModule pkgs.benchexec)
      ]);
      tools = [
        pkgs.rustc
        pkgs.cargo
        pkgs.rustfmt
        pkgs.clippy
        pkgs.cargo-nextest
        pkgs.m4
        pkgs.gitleaks
        pkgs.cargo-deny
      ];
    in {
      devShells.default = pkgs.mkShell {
        packages = tools ++ [ python ];
        NIX_NO_SELF_RPATH = "1";
      };
      devShells.ci-tools = pkgs.mkShell {
        packages = [
          benchPython
          pkgs.benchexec
          pkgs.gitleaks
          pkgs.git
          pkgs.coreutils
          pkgs.findutils
          pkgs.binutils
          pkgs.util-linux
          pkgs.zstd
          pkgs.bubblewrap
          pkgs.libseccomp.lib
        ];
        shellHook = ''
          export PATH=${lib.makeBinPath [ (lib.getBin pkgs.systemd) ]}:$PATH
        '';
      };
      devShells.bench = pkgs.mkShell {
        packages = tools ++ [
          benchPython
          pkgs.benchexec
          config.packages.smtcomp-dolmen
          config.packages.smtcomp-trace-executor
          config.packages.smtcomp-scrambler
          pkgs.bubblewrap
          pkgs.libseccomp.lib
          pkgs.util-linux
          pkgs.perf
          pkgs.zstd
          pkgs.git
        ];
        NIX_NO_SELF_RPATH = "1";
        shellHook = ''
          export PATH=${lib.makeBinPath [ (lib.getBin pkgs.systemd) ]}:$PATH
        '';
      };
    };
}
