"""Preflight for the submitted source tree and the exact upstream statement."""
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent
# google-deepmind/formal-conjectures @ 96463dae49a17c55981549f7ee072988f793956e
# FormalConjectures/Wikipedia/RotaBasisConjecture.lean, 'theorem' through ':= by'.
DIGEST = "92baf2dd34395818b08e7ba9f5c9bd1a973aab58c2aedb345010c19ca24e901a"
NAME = "RotaBasisConjecture.rota_basis_conjecture.variants.rank_le_three"
SHARP = "RotaBasisConjecture.rota_basis_conjecture.variants.rank_three_sharp"
DOUBLE = "RotaBasisConjecture.rota_basis_conjecture.variants.rank_three_two_partitions"
VECTOR = "RotaBasisConjecture.rota_basis_conjecture.variants.vector_space_rank_le_three"


def declaration(body, name):
    head = 'theorem ' + name.removeprefix('RotaBasisConjecture.') + ' '
    if body.count(head) != 1:
        raise SystemExit(f'expected one declaration of {name}')
    start = body.index(head)
    return body[start:body.index(':= by', start) + len(':= by')]


for path in ROOT.parent.rglob('*.lean'):
    if {'.git', '.lake'}.intersection(path.parts):
        continue
    if path.is_symlink():
        raise SystemExit(f'{path} is a symlink')
    source = path.read_text(encoding='utf-8')
    if len(source.splitlines()) > 10000:
        raise SystemExit(f'{path} exceeds the source length limit')
    if path.name != 'lakefile.lean' and not re.match(
            r'\s*(?:(?:/-(?![!/]).*?-/|--[^\n]*)\s*)*module\s*\n', source, re.S):
        raise SystemExit(f'{path} needs a module header')
    if path.parent == ROOT and path.name != 'Challenge.lean':
        bad = re.search(r'\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b', source)
        if bad:
            raise SystemExit(f'{path} contains {bad.group()}')

cfg = json.loads((ROOT / 'comparator.json').read_text())
if cfg['theorem_names'] != [NAME, VECTOR, DOUBLE, SHARP]:
    raise SystemExit('unexpected comparator targets')
challenge = (ROOT / 'Challenge.lean').read_text()
solution = (ROOT / 'Solution.lean').read_text()
for body in (challenge, solution):
    if '\nnamespace RotaBasisConjecture\n' not in body:
        raise SystemExit('wrong namespace')
    if hashlib.sha256(declaration(body, NAME).encode()).hexdigest() != DIGEST:
        raise SystemExit('matroid declaration differs from the pinned FC source')
    for target in (VECTOR, DOUBLE, SHARP):
        if declaration(body, target) != declaration(challenge, target):
            raise SystemExit(f'{target} declarations differ')
if len(sys.argv) == 2:
    upstream = Path(sys.argv[1]).read_text()
    if declaration(upstream, NAME) != declaration(challenge, NAME):
        raise SystemExit('upstream statement mismatch')
print('Source preflight OK. Formal Conjectures declaration SHA-256', DIGEST)
