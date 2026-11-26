{
  perSystem =
    {
      pkgs,
      lib,
      ...
    }:
    let
      ocamlPackages = pkgs.ocaml-ng.ocamlPackages_4_14;
      dolmenRevision = "871b9de26643052dfcfa5b47ee23785f0b983219";
      dolmenArchiveSha256 = "b6aff32797ec0809cdd7e5acd0923da68aae50dbec730dc0f70fce7646981214";
      dolmenArchiveUrl = "https://github.com/SMT-COMP/dolmen/archive/${dolmenRevision}.tar.gz";
      dolmenSource = pkgs.fetchurl {
        url = dolmenArchiveUrl;
        hash = "sha256-tq/zJ5fsCAnN1+Ws0JI9poquUNvscw3A9w/OdkaYEhQ=";
      };
      calciumSource = pkgs.fetchurl {
        url = "https://github.com/bobot/ocaml-flint/releases/download/0.3/flint-0.3.tbz";
        hash = "sha256-nOK/qIUqf4Qfi/S8ppXAm8bNdD6jHPFVlw5qY77eXyk=";
      };
      cmdliner = ocamlPackages.cmdliner.overrideAttrs {
        version = "1.3.0";
        src = pkgs.fetchurl {
          url = "https://erratique.ch/software/cmdliner/releases/cmdliner-1.3.0.tbz";
          hash = "sha256-joGA9XO0QPanqMII2rLK5KgjhP7HMtInhNG7bmQWjLs=";
        };
      };
      fmt = ocamlPackages.fmt.override { inherit cmdliner; };
      calcium = ocamlPackages.buildDunePackage {
        pname = "calcium";
        version = "0.3";
        src = calciumSource;
        nativeBuildInputs = [
          pkgs.pkg-config
          pkgs.autoconf
          pkgs.automake
          pkgs.libtool
        ];
        propagatedBuildInputs = [
          ocamlPackages.ctypes
          ocamlPackages.dune-configurator
          ocamlPackages.dune-site
          ocamlPackages.zarith
          pkgs.gmp
          pkgs.mpfr
        ];
        postPatch = ''
          substituteInPlace dune-project \
            --replace-fail '(lang dune 3.2)' '(lang dune 3.7)' \
            --replace-fail '(using ctypes 0.1)' '(using ctypes 0.3)'
        '';
        dontConfigure = true;
        buildPhase = ''
          runHook preBuild
          dune build @install -j "$NIX_BUILD_CORES"
          runHook postBuild
        '';
        installPhase = ''
          runHook preInstall
          dune install --prefix "$out" --libdir "$OCAMLFIND_DESTDIR"
          runHook postInstall
        '';
        doCheck = false;
      };
      dolmenCommon = {
        version = "0.8.1-smtcomp-${builtins.substring 0 7 dolmenRevision}";
        src = dolmenSource;
        doCheck = false;
      };
      dolmen = ocamlPackages.buildDunePackage (
        dolmenCommon
        // {
          pname = "dolmen";
          nativeBuildInputs = [ ocamlPackages.menhir ];
          propagatedBuildInputs = [
            ocamlPackages.menhirLib
            fmt
            ocamlPackages.seq
          ];
        }
      );
      dolmenType = ocamlPackages.buildDunePackage (
        dolmenCommon
        // {
          pname = "dolmen_type";
          propagatedBuildInputs = [
            dolmen
            ocamlPackages.spelll
            ocamlPackages.uutf
          ];
        }
      );
      dolmenLoop = ocamlPackages.buildDunePackage (
        dolmenCommon
        // {
          pname = "dolmen_loop";
          propagatedBuildInputs = [
            dolmen
            dolmenType
            ocamlPackages.gen
            ocamlPackages.pp_loc
          ];
        }
      );
      dolmenModel = ocamlPackages.buildDunePackage (
        dolmenCommon
        // {
          pname = "dolmen_model";
          propagatedBuildInputs = [
            dolmen
            dolmenLoop
            ocamlPackages.zarith
            ocamlPackages.farith
            calcium
          ];
        }
      );
      dolmenIdentity = pkgs.writeText "dolmen-source.json" (
        builtins.toJSON {
          schema = "axiom-smt-tool-source-v1";
          name = "dolmen";
          version = "0.8.1";
          source = {
            url = dolmenArchiveUrl;
            revision = dolmenRevision;
            sha256 = dolmenArchiveSha256;
          };
        }
      );
      competitionDolmen = ocamlPackages.buildDunePackage (
        dolmenCommon
        // {
          pname = "dolmen_bin";
          propagatedBuildInputs = [
            dolmen
            dolmenType
            dolmenLoop
            dolmenModel
            fmt
            cmdliner
          ];
          postInstall = ''
            install -Dm444 ${dolmenIdentity} \
              "$out/share/axiom-smt-verification/dolmen-source.json"
          '';
          meta = {
            description = "SMT-COMP pinned Dolmen model validator";
            homepage = "https://github.com/SMT-COMP/dolmen";
            license = lib.licenses.bsd2;
            mainProgram = "dolmen";
            platforms = lib.platforms.unix;
          };
        }
      );
      traceExecutorRevision = "6a38c2aeaaf0e53db7fe9342587ddc8b66099573";
      traceExecutor = pkgs.stdenv.mkDerivation {
        pname = "smtcomp-trace-executor";
        version = builtins.substring 0 7 traceExecutorRevision;
        src = pkgs.fetchurl {
          url = "https://github.com/SMT-COMP/trace-executor/archive/${traceExecutorRevision}.tar.gz";
          hash = "sha256-ORcetdatAkn6wF6eDQpHIJERzmWGFa05LnWMee51Rsw=";
        };
        makeFlags = [ "smtlib2_trace_executor" ];
        installPhase = ''
          runHook preInstall
          install -Dm755 smtlib2_trace_executor "$out/bin/smtlib2_trace_executor"
          runHook postInstall
        '';
        meta = {
          description = "Official SMT-COMP incremental trace executor";
          homepage = "https://github.com/SMT-COMP/trace-executor";
          license = lib.licenses.mit;
          mainProgram = "smtlib2_trace_executor";
          platforms = lib.platforms.unix;
        };
      };
    in
    {
      packages = {
        smtcomp-dolmen = competitionDolmen;
        smtcomp-trace-executor = traceExecutor;
      };
    };
}
