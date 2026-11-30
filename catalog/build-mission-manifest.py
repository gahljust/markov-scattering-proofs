#!/usr/bin/env python3
"""Classify the 4.24 inventory for triage; labels are heuristic, not claims."""
import csv, gzip, pathlib, collections

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent / 'original-lean-4.24'
QUEUE = HERE / 'module-queue.tsv'
ROWS = HERE / 'theorem_review_queue.tsv.gz'

def family(name):
    n = name.lower()
    if any(k in n for k in ('moller', 'beamnormal', 'compton', 'bhabha', 'annihilation', 'eikonal', 'fourlegbridge', 'helicity', 'spinor')): return 'moller'
    if any(k in n for k in ('loop', 'gauge', 'graphmomentum', 'vacuum', 'photon', 'ward', 'polarization', 'sewing', 'gravity', 'amplitude', 'bubble', 'polygon')): return 'loops-gauge'
    if any(k in n for k in ('spacetime', 'lorentz', 'dirac', 'weyl', 'minkowski', 'relativity', 'causal', 'boost', 'metric', 'dimension')): return 'spacetime'
    if any(k in n for k in ('particle', 'mass', 'charged', 'charge', 'standardmodel', 'fermion', 'spectrum', 'generation', 'anomaly', 'color', 'electroweak')): return 'particles'
    if any(k in n for k in ('observ', 'moment', 'belief', 'information', 'sensor', 'readout', 'posterior', 'neutral', 'measurement', 'spectral', 'certificate', 'parity')): return 'observation-moments'
    return 'planar-trace'

with QUEUE.open() as f: modules = list(csv.DictReader(f, delimiter='\t'))
modules = [m for m in modules if m['module'] != 'MarkovScattering']
assert len(modules) == 353
lookup = {m['module']: family(m['module']) for m in modules}
with (HERE/'mission-modules.tsv').open('w') as f:
    fields = ['module','source','source_sha256','topological_rank','direct_project_imports','source_public_theorem_candidates','mission_family']
    out=csv.DictWriter(f, fields, delimiter='\t', lineterminator='\n'); out.writeheader()
    for m in modules: out.writerow({**{k:m[k] for k in fields[:-1]}, 'mission_family':lookup[m['module']]})
with gzip.open(ROWS, 'rt') as f: rows=list(csv.DictReader(f, delimiter='\t'))
rows=[r for r in rows if r['review_status']=='source_identifier_match']
assert len(rows)==2658 and all(r['module'] in lookup for r in rows)
with gzip.open(HERE/'mission-candidates.tsv.gz', 'wt') as f:
    out=csv.DictWriter(f, list(rows[0])+['mission_family'], delimiter='\t', lineterminator='\n'); out.writeheader()
    for r in rows: out.writerow({**r,'mission_family':lookup[r['module']]})
print('modules', len(modules), collections.Counter(lookup.values()))
print('candidates',len(rows),collections.Counter(lookup[r['module']] for r in rows))
