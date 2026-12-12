#!/usr/bin/env bash
# Verify ModelBInterface.lean: standalone Lean check, warnings as errors,
# transitive axiom audit (standard axioms only), escape scan.
# Core-only (import Init), toolchain leanprover/lean4:v4.35.0-rc2.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lean_bin=${LEAN:-$HOME/.elan/toolchains/leanprover--lean4---v4.35.0-rc2/bin/lean}
"$lean_bin" --version
"$lean_bin" --version | grep -Fq '4.35.0-rc2'
if grep -nE '\bsorry\b|\badmit\b|\bnative_decide\b' ModelBInterface.lean; then
  echo "FAIL: escape found in ModelBInterface.lean" >&2
  exit 1
fi
if grep -nE '^axiom ' ModelBInterface.lean; then
  echo "FAIL: axiom declaration in ModelBInterface.lean" >&2
  exit 1
fi
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
"$lean_bin" -DwarningAsError=true ModelBInterface.lean | tee "$temp/lean.log"
python3 - "$temp" <<'PY'
import re, sys
from pathlib import Path
log = (Path(sys.argv[1]) / "lean.log").read_text()
hits = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", log, re.M)
hits += [(n, "") for n in re.findall(
    r"^'([^']+)' does not depend on any axioms$", log, re.M)]
assert len(hits) == len({n for n, _ in hits}) == 14, (
    "expected 14 audited declarations, got", len(hits))
for name, axioms in hits:
    ax = set(axioms.split(", ")) if axioms else set()
    assert ax <= {"propext", "Quot.sound", "Classical.choice"}, (name, axioms)
    assert "sorryAx" not in ax, (name, axioms)
print("14 named declarations passed transitive axiom audit (standard axioms only)")
PY
python3 check_model_b.py
