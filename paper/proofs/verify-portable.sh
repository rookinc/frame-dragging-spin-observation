#!/usr/bin/env bash
# Verify the two new modules and five standalone corollaries with the actual
# pinned Lean kernel. Uses a temporary Lake project, no third-party packages.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/Thalion"
cp "$here"/upstream/*.lean "$here"/FrameSpin{Native,Observation}.lean "$tmp/Thalion/"
cp "$here/SpatialPhaseCorollaries.lean" "$tmp/"
cd "$tmp"
printf 'leanprover/lean4:v4.16.0\n' > lean-toolchain
printf 'name = "frameSpinCheck"\nversion = "1.0.0"\ndefaultTargets = ["Thalion"]\n[[lean_lib]]\nname = "Thalion"\n' > lakefile.toml
printf 'import Thalion.FrameSpinNative\n' > Thalion.lean
version=$(lake env lean --version)
case "$version" in *'version 4.16.0,'*) ;; *) echo "Wrong Lean version: $version" >&2; exit 1;; esac
printf '%s\n' "$version"
lake build
lake env lean SpatialPhaseCorollaries.lean > corollaries.txt
diff -u "$here/spatial-corollaries-audit.txt" corollaries.txt
printf 'import Lean\nimport Thalion\nopen Lean Elab Command\n' > Check.lean
cat >> Check.lean <<'LEAN'
run_cmd do
  let env ← getEnv
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let names := env.constants.fold (fun xs n ci =>
    if (`Thalion.FrameSpinObservation).isPrefixOf n && !ci.isUnsafe && !ci.isPartial then xs.push n else xs)
    (#[] : Array Name)
  for name in names do
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do throwError "Unexpected {ax} in {name}"
  unless names.size > 0 do throwError "No extension declarations found"
  logInfo m!"New extension, {names.size} safe declarations audited."
LEAN
lake env lean Check.lean
