#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version | grep -F 'version 4.36.0'
python3 generate.py | diff -u RotaCertificate.lean -
lake build RotaCertificate
lake env leanchecker RotaCertificate
