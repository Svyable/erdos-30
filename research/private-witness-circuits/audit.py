import re
import sys
from pathlib import Path
source=Path(__file__).with_name("OwnerCircuit.lean").read_text()
source=re.sub(r"/-.*?-/","",source,flags=re.S)
source=re.sub(r"--[^\n]*","",source)
if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b",source):
    raise RuntimeError("proof bypass")
expected={"Erdos30.OwnerCircuit."+v for v in re.findall(r"#print axioms (\w+)",source)}
rows=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",Path(sys.argv[1]).read_text())
if len(expected)!=16 or len(rows)!=len(expected) or {r[0] for r in rows}!=expected:
    raise RuntimeError("unexpected audit inventory")
for name,ax in rows:
    if {x.strip() for x in ax.split(",") if x.strip()}-{"propext","Classical.choice","Quot.sound"}:
        raise RuntimeError((name,ax))
print("PASS 16 named declarations; standard axioms only")

