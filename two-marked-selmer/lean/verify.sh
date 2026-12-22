#!/bin/sh
# From a clean checkout with Git and Lean's toolchain manager:
#   lake exe cache get       # optional precompiled mathlib dependencies
#   sh verify.sh
# Keep the supplied manifest. Lake fetches missing pinned dependencies.
set -eu
cd "$(dirname "$0")"
unset LEAN_PATH LEAN_SRC_PATH
version=$(lake env lean --version)
printf '%s\n' "$version"
case "$version" in
  *"version 4.36.0,"*) ;;
  *) echo "Expected Lean 4.36.0 from lean-toolchain" >&2; exit 1 ;;
esac

# Lake handles the transitive imports with warningAsError for this library.
lake build +Verify:olean
# Always show the statement checks and axiom report, including on a warm build.
exec lake env lean -DwarningAsError=true Verify.lean
