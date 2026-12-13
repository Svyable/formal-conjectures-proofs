#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
config=$(mktemp)
trap 'rm -f "$config"' EXIT
python3 - "$config" "$(lean --print-prefix)" <<'PY'
import json
from pathlib import Path
import sys

dest, prefix = sys.argv[1:]
cfg = json.loads(Path('comparator.json').read_text())
cfg.pop('enable_nanoda', None)
cfg['external_kernels'] = {
    'nanoda': [f'{prefix}/bin/nanoda_bin'],
    'con-ron': [f'{prefix}/bin/con-ron'],
}
Path(dest).write_text(json.dumps(cfg))
PY
lake comparator --config "$config"
