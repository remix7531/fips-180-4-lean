{
  description = "FIPS PUB 180-4, a literate Lean 4 specification of the Secure Hash Standard";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-parts.url = "github:hercules-ci/flake-parts";
    flake-parts.inputs.nixpkgs-lib.follows = "nixpkgs";
  };

  outputs = inputs@{ flake-parts, ... }:
    flake-parts.lib.mkFlake { inherit inputs; } {
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];

      perSystem = { pkgs, ... }:
        let
          inherit (pkgs) lib;
          leanVersion = lib.removePrefix "leanprover/lean4:v" (lib.trim (builtins.readFile ./lean-toolchain));
          buildLakePackage =
            assert lib.assertMsg (pkgs.lean4.version == leanVersion)
              "nixpkgs ships Lean ${pkgs.lean4.version}, but lean-toolchain asks for ${leanVersion}.";
            pkgs.buildLakePackage.override { inherit (pkgs) lean4; };
        in
        {
          packages.default = buildLakePackage {
            pname = "fips-pub-180-4";
            version = "0.1.0";
            meta.license = lib.licenses.lgpl3Plus;
            src = lib.fileset.toSource {
              root = ./.;
              fileset = lib.fileset.unions [
                ./LICENSE ./README.md ./lakefile.lean ./lake-manifest.json ./lean-toolchain
                ./spec.lean ./spec ./impl ./equiv ./scripts ./tests
              ];
            };
            # Refresh after every `lake update`: a stale hash is not caught where the old dependencies are already in the store.
            lakeHash = "sha256-E8LC20KqCAhVIiFO72R8yVAMmvTxgK2odhM0ackhXno=";
            buildTargets = [ "spec" "impl" "equiv" "tests" "cavp" ];

            doCheck = true;
            checkPhase = ''
              runHook preCheck
              lake test -- --fast
              runHook postCheck
            '';

            # The bundled fixtures are relative to the package root.
            postInstall = ''
              rm "$out/bin/cavp"
              cat > "$out/bin/cavp" <<EOF
              #!${pkgs.runtimeShell}
              set -e
              cd "$out"
              exec "$out/.lake/build/bin/cavp" "\$@"
              EOF
              chmod +x "$out/bin/cavp"
            '';
            doInstallCheck = true;
            installCheckPhase = ''
              runHook preInstallCheck
              (cd "$TMPDIR" && "$out/bin/cavp" --spec --alg=SHA1 --no-monte --fast)
              runHook postInstallCheck
            '';
          };
          devShells.default = pkgs.mkShell {
            packages = with pkgs; [ elan lean-lsp-mcp pandoc ];
          };
        };
    };
}
