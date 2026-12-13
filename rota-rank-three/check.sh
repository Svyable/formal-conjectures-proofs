#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version | grep -F 'version 4.36.0'
python3 generate.py | diff -u RotaCertificate.lean -
lake exe cache get Mathlib.Combinatorics.Matroid.Rank.ENat Mathlib.Tactic.FinCases Mathlib.Tactic.Tauto Mathlib.Tactic.Choose
lake build
lake env lean -DwarningAsError=true Audit.lean | tee audit.log
grep -F "'RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
for mod in RotaRules RotaCertificate RotaGrid Solution; do
  lake env leanchecker "$mod"
done
lake env leanexport RotaRules RotaCertificate RotaGrid Solution -- RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three > proof.jsonl
lake env leanchecker --from-export proof.jsonl
lake env lean4lean --import proof.jsonl
