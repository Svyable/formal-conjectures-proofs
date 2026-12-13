from pathlib import Path
import re
import sys
for file in ("SidonBlockers.lean", "SidonDeficiency.lean"):
    s = Path(file).read_text()
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_tac|run_elab)\b", s):
        raise SystemExit("Proof escape: " + file)
log = Path(sys.argv[1]).read_text()
expected = {"SidonDeficiency.deficiency_pointwise", "SidonDeficiency.maximal_deficiency_le", "SidonDeficiency.maximal_card_bound"}
records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log, re.S)
records += [(name, "") for name in re.findall(r"'([^']+)' does not depend on any axioms", log)]
if len(records) != len(expected) or {name for name, _ in records} != expected:
    raise SystemExit("Wrong axiom inventory: " + repr(records))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, raw in records:
    used = {x.strip() for x in raw.split(",") if x.strip()}
    if not used <= allowed:
        raise SystemExit(name + ": unexpected axioms " + repr(used - allowed))
print("PASS: all three exact declarations; standard axioms only; no source proof escapes")
