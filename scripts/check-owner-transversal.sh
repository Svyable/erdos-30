#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build_dir=$(mktemp -d)
trap 'rm -rf "$build_dir"' EXIT
git rev-parse HEAD
lake env lean --version
python3 - <<'PY'
import re
from pathlib import Path
for name in ("OwnerTransversal.lean","OwnerTransversalAudit.lean"):
    text=Path(name).read_text()
    text=re.sub(r"/\-.*?\-/","",text,flags=re.S)
    text=re.sub(r"--[^\n]*","",text)
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s",text,re.M):
        raise SystemExit("proof escape in "+name)
PY
lake env lean -DwarningAsError=true -o "$build_dir/OwnerTransversal.olean" OwnerTransversal.lean | tee "$build_dir/core.log"
LEAN_PATH="$build_dir" lake env lean -DwarningAsError=true OwnerTransversalAudit.lean | tee "$build_dir/audit.log"
cat "$build_dir/core.log" "$build_dir/audit.log" > "$build_dir/all.log"
cat "$build_dir/all.log"
python3 - "$build_dir/all.log" <<'PY'
import re,sys
from pathlib import Path
expected=set("""owner_unique owner_sum_ne_of_diff_ne posDiffs_disjoint present_le_internal_add_bulk bulk_ge_present_sub_internal isSidonDiff_iff_isSidonSum legacy_difference_iff_subsingleton three_point_sidon three_point_sidon_sum arithmetic_progression_not_sidon perturbed_set_not_sidon two_points_refute_legacy""".split())
allowed={"propext","Classical.choice","Quot.sound"}
found=set()
for name,axs in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",Path(sys.argv[1]).read_text()):
    if not {a.strip() for a in axs.split(",") if a.strip()} <= allowed:
        raise SystemExit((name,axs))
    if name.startswith("OwnerTransversal."): found.add(name.split(".")[-1])
for name in re.findall(r"'([^']+)' does not depend on any axioms",Path(sys.argv[1]).read_text()):
    if name.startswith("OwnerTransversal."): found.add(name.split(".")[-1])
if found != expected: raise SystemExit(("audit mismatch",expected-found,found-expected))
print("12 named declaration audits PASS; standard axioms only")
PY
