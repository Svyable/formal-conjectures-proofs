#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version | grep -F 'version 4.36.0'
python3 generate.py | diff -u RotaCertificate.lean -
python3 double.py | diff -u RotaDouble.lean -
python3 preflight.py
python3 example.py
bash cache.sh
lake build
for src in RotaRules RotaCertificate RotaDouble RotaGrid Solution; do
  lake env lean -DwarningAsError=true "$src.lean"
done
lake env lean -DwarningAsError=true Audit.lean | tee audit.log
python3 - <<'PY'
from pathlib import Path
import re, json

log = Path('audit.log').read_text()
cfg = json.loads(Path('comparator.json').read_text())
for name in cfg['theorem_names']:
    result = re.search(re.escape("'" + name + "'") + r" depends on axioms:\s*\[([^\]]*)\]", log)
    if not result or set(map(str.strip, result[1].split(','))) != {'propext','Quot.sound','Classical.choice'}:
        raise SystemExit('Unexpected or missing axiom report for ' + name)
PY
for mod in RotaRules RotaCertificate RotaDouble RotaGrid Solution; do
  lake env leanchecker "$mod"
done
lake env leanexport RotaRules RotaCertificate RotaDouble RotaGrid Solution -- RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three RotaBasisConjecture.rota_basis_conjecture.variants.vector_space_rank_le_three RotaBasisConjecture.rota_basis_conjecture.variants.rank_three_two_partitions RotaBasisConjecture.rota_basis_conjecture.variants.rank_three_sharp > proof.jsonl
lake env leanchecker --from-export proof.jsonl
lake env lean4lean --import proof.jsonl
