#!/usr/bin/env bash
set -euo pipefail
PORT="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$PORT/../.." && pwd)"
RENEWAL="$ROOT/research/renewal-deficit-port"
SHA=d0fed5eb17a0426516170aabfd993b93ab1614cd
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT
cd "$ROOT"
lake exe cache get
lake build Erdos30
lake env lean -DwarningAsError=true "$PORT/Rank.lean" 2>&1 | tee "$WORK/root.log"
python3 "$PORT/replay.py"
python3 -O "$PORT/replay.py"
git init -q "$WORK/donor"
git -C "$WORK/donor" remote add origin https://github.com/hhmm-umr/finite-sidon-upper-bound.git
git -C "$WORK/donor" fetch --depth=1 origin "$SHA"
git -C "$WORK/donor" checkout -q --detach FETCH_HEAD
test "$(git -C "$WORK/donor" rev-parse HEAD)" = "$SHA"
python3 "$RENEWAL/generate.py" "$WORK/donor"
cp "$RENEWAL/Coefficient.lean" "$RENEWAL/Certificate.lean" "$WORK/donor/"
sed '1s/import Erdos30/import SidonUpperBound/' "$PORT/Rank.lean" > "$WORK/donor/WrapRank.lean"
cp "$PORT/RenewalBridge.lean" "$WORK/donor/"
cd "$WORK/donor"
lean --version
lake exe cache get
lake build SidonUpperBound
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Coefficient.olean Coefficient.lean 2>&1 | tee "$WORK/coeff.log"
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Certificate.olean Certificate.lean 2>&1 | tee "$WORK/cert.log"
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/WrapRank.olean WrapRank.lean 2>&1 | tee "$WORK/port.log"
lake env lean -DwarningAsError=true RenewalBridge.lean 2>&1 | tee "$WORK/bridge.log"
python3 - "$WORK" "$PORT" <<'PY'
import re,sys
from pathlib import Path
w,p=map(Path,sys.argv[1:])
allowed={'propext','Classical.choice','Quot.sound'}
for source,logs,count in [('Rank.lean',['root.log','port.log'],32),('RenewalBridge.lean',['bridge.log'],4)]:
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
