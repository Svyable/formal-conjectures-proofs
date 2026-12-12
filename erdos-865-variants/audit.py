#!/usr/bin/env python3
"""Check every named public proof and reject missing or unapproved axioms."""
from pathlib import Path
import re
import subprocess

audit = Path("Audit.lean").read_text()
expected = set(re.findall(r"#print axioms (Erdos865\.\w+)", audit))
if len(expected) != 20:
    raise SystemExit("Audit declaration inventory changed unexpectedly")
for path in Path("Erdos865").glob("*.lean"):
    source = path.read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\b", source, re.M):
        raise SystemExit(f"Forbidden proof escape in {path}")
result = subprocess.run(
    ["lake", "env", "lean", "-DwarningAsError=true", "Audit.lean"],
    text=True, capture_output=True)
print(result.stdout, end="")
print(result.stderr, end="")
if result.returncode:
    raise SystemExit(result.returncode)
allowed = {"propext", "Classical.choice", "Quot.sound"}
observed = {}
for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.S):
    name, axioms = match.groups()
    observed[name] = {a.strip() for a in axioms.split(",") if a.strip()}
for match in re.finditer(r"'([^']+)' does not depend on any axioms", result.stdout):
    observed[match.group(1)] = set()
if set(observed) != expected:
    raise SystemExit(f"Audit mismatch: missing={expected-set(observed)}, extra={set(observed)-expected}")
bad = {name: axioms-allowed for name, axioms in observed.items() if not axioms <= allowed}
if bad:
    raise SystemExit(f"Unapproved axioms: {bad}")
print(f"PASS: {len(expected)} declarations; only standard axioms")
