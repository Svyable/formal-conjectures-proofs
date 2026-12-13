from pathlib import Path
import re
import sys
s = Path("PaschRigidity.lean").read_text()
s = re.sub(r"/-.*?-/", "", s, flags=re.S)
s = re.sub(r"--[^\n]*", "", s)
if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_tac|run_elab)\b", s):
    raise SystemExit("Proof escape")
log = Path(sys.argv[1]).read_text()
expected = {"Erdos757.PaschRigidity.pasch_affine_rigidity", "Erdos757.PaschRigidity.witness_realizes_pasch"}
records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
records += [(n, "") for n in re.findall(r"'([^']+)' does not depend on any axioms", log)]
if len(records) != len(expected) or {n for n, _ in records} != expected:
    raise SystemExit("Wrong axiom inventory: " + repr(records))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for n, raw in records:
    used = {x.strip() for x in raw.split(",") if x.strip()}
    if not used <= allowed:
        raise SystemExit(n + ": unexpected axioms " + repr(used - allowed))
print("PASS: exact two exports; standard axioms only; no source proof escapes")
