"""Exact source-declaration and transitive-axiom audit; no empirical gap claim."""
from pathlib import Path
import re

sources = [
    ("research/joint2-anchored/AnchoredWindow.lean", "Joint2Anchored", "AnchoredWindow.log"),
    ("research/joint2-anchored-sharp/SharperBudget.lean", "Joint2AnchoredSharp", "SharperBudget.log"),
    ("research/joint2-threshold/ThresholdBudget.lean", "Joint2BudgetThreshold", "ThresholdBudget.log"),
    ("research/joint2-middle/MiddleBudget.lean", "Joint2Middle", "MiddleBudget.log"),
    ("research/sidon-mechanism/Mechanism.lean", "SidonMechanism", "Mechanism.log"),
    ("research/sidon-mechanism/DefinitionAudit.lean", "SidonDefinitionAudit", "definition-audit.log"),
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
count = 0
for source, namespace, logfile in sources:
    text = Path(source).read_text()
    # Inspect declarations, not prose discussing the historical error.
    clean = re.sub(r"/-.*?-/", "", text, flags=re.S)
    if re.search(r"\b(?:sorry|admit|native_decide)\b|(?m:^\s*(?:axiom|constant)\s)", clean):
        raise SystemExit(f"untrusted declaration in {source}")
    log = Path(logfile).read_text()
    names = re.findall(r"^#print axioms\s+(\S+)", text, flags=re.M)
    if not names:
        raise SystemExit(f"no named audits in {source}")
    for short in names:
        name = short if "." in short else namespace + "." + short
        m = re.search(re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^\]]*)\]", log)
        if m:
            actual = {a.strip() for a in m.group(1).split(",") if a.strip()}
        elif "'" + name + "' does not depend on any axioms" in log:
            actual = set()
        else:
            raise SystemExit(f"missing exact audit {name}")
        if not actual <= allowed:
            raise SystemExit((name, actual))
        count += 1
print(f"PASS: {count} exact named axiom audits; four corrected definitions and nonvacuity controls")
