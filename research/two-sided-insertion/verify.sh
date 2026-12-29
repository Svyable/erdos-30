#!/usr/bin/env bash
set -euo pipefail
PORT="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$PORT/../.." && pwd)"
WRAP="$ROOT/research/wrap-rank-obstruction"
RENEWAL="$ROOT/research/renewal-deficit-port"
SHA=d0fed5eb17a0426516170aabfd993b93ab1614cd
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

cd "$ROOT"
lake exe cache get
lake build Erdos30
ROOT_LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir "$WORK/root"
cp "$PORT/Insertion.lean" "$WORK/root/InsertionRepair.lean"
cp "$WRAP/Rank.lean" "$WORK/root/WrapRank.lean"
cp "$PORT/WrapRepair.lean" "$WORK/root/"
(
  cd "$WORK/root"
  export LEAN_PATH="$WORK/root:$ROOT_LEAN_PATH"
  lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true -o InsertionRepair.olean InsertionRepair.lean 2>&1 | tee "$WORK/insert-root.log"
  lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true -o WrapRank.olean WrapRank.lean
  lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true WrapRepair.lean 2>&1 | tee "$WORK/wrap-root.log"
)
python3 "$PORT/replay.py"
python3 -O "$PORT/replay.py"
git init -q "$WORK/donor"
git -C "$WORK/donor" remote add origin https://github.com/hhmm-umr/finite-sidon-upper-bound.git
git -C "$WORK/donor" fetch --depth=1 origin "$SHA"
git -C "$WORK/donor" checkout -q --detach FETCH_HEAD
test "$(git -C "$WORK/donor" rev-parse HEAD)" = "$SHA"
python3 "$RENEWAL/generate.py" "$WORK/donor"
cp "$RENEWAL/Coefficient.lean" "$RENEWAL/Certificate.lean" "$WORK/donor/"
cp "$WRAP/RenewalBridge.lean" "$WORK/donor/"
sed '1s/import Erdos30/import SidonUpperBound/' "$WRAP/Rank.lean" > "$WORK/donor/WrapRank.lean"
sed '1s/import Erdos30/import SidonUpperBound/' "$PORT/Insertion.lean" > "$WORK/donor/InsertionRepair.lean"
cp "$PORT/WrapRepair.lean" "$PORT/RepairRenewal.lean" "$WORK/donor/"
cd "$WORK/donor"
lake exe cache get
lake build SidonUpperBound
for f in Coefficient Certificate WrapRank RenewalBridge; do
  lake env lean -DwarningAsError=true -o ".lake/build/lib/lean/$f.olean" "$f.lean"
done
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/InsertionRepair.olean InsertionRepair.lean 2>&1 | tee "$WORK/insert-donor.log"
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/WrapRepair.olean WrapRepair.lean 2>&1 | tee "$WORK/wrap-donor.log"
lake env lean -DwarningAsError=true RepairRenewal.lean 2>&1 | tee "$WORK/renewal.log"
python3 - "$WORK" "$PORT" <<'PY'
from pathlib import Path
import re,sys
w,p=map(Path,sys.argv[1:])
allowed={'propext','Classical.choice','Quot.sound'}
for source,logs,count in [
    ('Insertion.lean',['insert-root.log','insert-donor.log'],9),
    ('WrapRepair.lean',['wrap-root.log','wrap-donor.log'],3),
    ('RepairRenewal.lean',['renewal.log'],1)]:
    c=re.sub(r'/-.*?-/', '', (p/source).read_text(),flags=re.S)
    if re.search(r'\b(sorry|admit|native_decide|axiom)\b',c):
        raise SystemExit('forbidden proof escape '+source)
    names=re.findall(r'^#print axioms ([^\s]+)',c,flags=re.M)
    if len(names)!=count or len(set(names))!=count:
        raise SystemExit('incorrect audit inventory')
    for log in logs:
        s=(w/log).read_text()
        for n in names:
            m=re.search(re.escape("'"+n+"'")+r" depends on axioms: \[([^\]]*)\]",s)
            if m: ax={x.strip() for x in m.group(1).split(',') if x.strip()}
            elif "'"+n+"' does not depend on any axioms" in s: ax=set()
            else: raise SystemExit('missing audit '+n+' in '+log)
            if not ax<=allowed: raise SystemExit((n,ax))
        print('PASS',log,count,'named declarations')
PY
