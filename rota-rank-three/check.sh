#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version | grep -F 'version 4.36.0'
python3 generate.py | diff -u RotaCertificate.lean -
lake exe cache get Mathlib.Combinatorics.Matroid.Rank.ENat Mathlib.Tactic.FinCases Mathlib.Tactic.Tauto
lake build RotaGrid
lake env leanchecker RotaGrid
