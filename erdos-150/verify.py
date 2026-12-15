"""Verify the pinned statement, proof source, and both module exports."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import tempfile
import urllib.request

root = Path(__file__).resolve().parent
theorem = "Erdos150.erdos_150.variants.erdos_nesetril"
allowed = {"propext", "Classical.choice", "Quot.sound"}
pin = "065356127b1dc0016f66b7283ce0ce2c4055aa55"
rev = subprocess.check_output(
    ["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"], text=True).strip()
assert rev == pin, rev
version = subprocess.check_output(["lake", "env", "lean", "--version"], text=True)
assert "version 4.35.0-rc2," in version, version
print(version.strip())
print("Mathlib:", rev)
url = ("https://raw.githubusercontent.com/google-deepmind/formal-conjectures/"
       "e45e0484418a66ec3bf9a9abcf36a5aa40fd7268/"
       "FormalConjectures/ErdosProblems/150.lean")
with urllib.request.urlopen(url, timeout=30) as response:
    upstream = response.read()
solution = (root / "Solution.lean").read_bytes()
for start, stop in [
    (b"def IsMinimalCut ", b"\n\n"),
    (b"noncomputable def maxMinimalCuts ", b"\n\n"),
    (b"theorem erdos_150.variants.erdos_nesetril :", b" := by"),
]:
    begin = upstream.index(start)
    expected = upstream[begin:upstream.index(stop, begin)]
    assert solution.count(expected) == 1, start
    print("BYTE MATCH", start.decode(), hashlib.sha256(expected).hexdigest())
config = json.loads((root / "comparator.json").read_text())
assert config["theorem_names"] == [theorem]
assert set(config["definition_names"]) == {"Erdos150.IsMinimalCut", "Erdos150.maxMinimalCuts"}
assert set(config["permitted_axioms"]) == allowed
for path in root.glob("*.lean"):
    assert not re.search(
        rb"\b(?:sorry|admit|axiom|sorryAx|native_decide|unsafe|run_tac|run_elab)\b",
        path.read_bytes()), path
with tempfile.TemporaryDirectory(prefix="erdos150-axioms-") as tmp:
    for module in ("Challenge", "Solution"):
        path = Path(tmp) / (module + "Audit.lean")
        path.write_text("import " + module + "\n#print axioms " + theorem + "\n")
        result = subprocess.run(["lake", "env", "lean", str(path)], cwd=root,
                                text=True, capture_output=True, check=True)
        print(result.stdout, end="")
        print(result.stderr, end="")
        records = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                             result.stdout + result.stderr, re.S)
        assert len(records) == 1 and records[0][0] == theorem, (module, records)
        assert {x.strip() for x in records[0][1].split(",")} <= allowed, records
print("PASS: pinned statement and definitions; both exports use standard axioms only")
