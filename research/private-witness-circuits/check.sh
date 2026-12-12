#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
p=research/private-witness-circuits
m="${ERDOS30_MATHLIB:?provide pinned Mathlib workspace}"
test "$(git -C "$m" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test "$(cat "$m/lean-toolchain")" = leanprover/lean4:v4.36.0
if [[ -n "${ERDOS30_MATHLIB_PATH:-}" ]]; then
  export LEAN_PATH="$ERDOS30_MATHLIB_PATH"
else
  export LEAN_PATH="$(cd "$m" && lake env printenv LEAN_PATH)"
fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean +leanprover/lean4:v4.36.0 --version
lean +leanprover/lean4:v4.36.0 -j1 -DwarningAsError=true "$p/OwnerCircuit.lean" | tee "$tmp/audit.log"
python3 "$p/audit.py" "$tmp/audit.log"
python3 "$p/replay.py"
python3 -O "$p/replay.py"
git rev-parse HEAD
git hash-object "$p/OwnerCircuit.lean"
printf 'OWNER_CIRCUIT_EXIT=0\n'

