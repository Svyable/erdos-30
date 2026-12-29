#!/usr/bin/env bash
# An isolated, pinned Lean 4.36 replay. Does not alter the main project toolchain.
set -euo pipefail
PORT="$(cd "$(dirname "$0")" && pwd)"
SHA=d0fed5eb17a0426516170aabfd993b93ab1614cd
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
git init -q "$WORK/donor"
git -C "$WORK/donor" remote add origin https://github.com/hhmm-umr/finite-sidon-upper-bound.git
git -C "$WORK/donor" fetch --depth=1 origin "$SHA"
git -C "$WORK/donor" checkout -q --detach FETCH_HEAD
test "$(git -C "$WORK/donor" rev-parse HEAD)" = "$SHA"
python3 "$PORT/generate.py" "$WORK/donor"
cp "$PORT/Coefficient.lean" "$PORT/Certificate.lean" "$WORK/donor/"
cd "$WORK/donor"
lean --version
lake exe cache get
lake build SidonUpperBound
lake env lean -DwarningAsError=true SidonUpperBound/SidonL2.lean 2>&1 | tee "$WORK/identity.log"
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Coefficient.olean Coefficient.lean 2>&1 | tee "$WORK/scalar.log"
lake env lean -DwarningAsError=true Certificate.lean 2>&1 | tee "$WORK/certificate.log"
python3 "$PORT/replay.py"
python3 -O "$PORT/replay.py"
python3 - "$WORK" "$PORT" <<'PY'
from pathlib import Path
import re
import sys
work, port = map(Path, sys.argv[1:])
names = {
    "SidonUpperBound.innerNu_S_S_exact",
    "SidonUpperBound.sidon_Gram",
    "RenewalDeficitPort.coefficient_094",
    "RenewalDeficitPort.budget_identity",
    "RenewalDeficitPort.budget_nonnegative",
    "RenewalDeficitPort.actual_budget",
    "RenewalDeficitPort.kernel_half_lower",
    "RenewalDeficitPort.early_missing_weight",
    "RenewalDeficitPort.innerNu_self_nonneg",
    "RenewalDeficitPort.sidon_weighted_094",
    "RenewalDeficitPort.leapfrog_obstruction",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
log = "\n".join((work / p).read_text() for p in
                ["identity.log", "scalar.log", "certificate.log"])
for name in sorted(names):
    m = re.search(re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]*)\]", log)
    if m:
        actual = {s.strip() for s in m.group(1).split(",") if s.strip()}
    elif "'" + name + "' does not depend on any axioms" in log:
        actual = set()
    else:
        raise SystemExit("missing axiom receipt: " + name)
    if not actual <= allowed:
        raise SystemExit((name, actual))
    print("PASS", name, sorted(actual))
for file in ["Coefficient.lean", "Certificate.lean"]:
    code = re.sub(r"/-.*?-/", "", (port / file).read_text(), flags=re.S)
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b", code):
        raise SystemExit("forbidden proof escape in " + file)
print("PASS all 11 declaration audits")
PY
