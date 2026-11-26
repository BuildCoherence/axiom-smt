{
  perSystem = { pkgs, lib, ... }: {
    packages.smtcomp-scrambler = pkgs.stdenv.mkDerivation {
      pname = "smtcomp-scrambler";
      version = "2f2dbcd";
      src = pkgs.fetchgit {
        url = "https://github.com/SMT-COMP/scrambler.git";
        rev = "2f2dbcd69d98894031c6359add0a898cd071bd98";
        hash = "sha256-3e5NVpjEnO6zgcEXXbvO/uqa0wXthJtIuVsPEaOVUhw=";
        fetchSubmodules = false;
      };
      nativeBuildInputs = [ pkgs.flex pkgs.bison ];
      makeFlags = [ "scrambler" ];
      installPhase = ''
        runHook preInstall
        install -Dm755 scrambler "$out/bin/scrambler"
        runHook postInstall
      '';
      meta = {
        description = "Official SMT-COMP scrambler";
        license = lib.licenses.mit;
        mainProgram = "scrambler";
        platforms = lib.platforms.linux;
      };
    };
  };
}
