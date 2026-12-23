"""Offline checks for the frozen Phase 7B record. No new numerical experiments."""
import argparse
import hashlib
import json
import re
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise SystemExit('Assertions must be enabled')
H = Path(__file__).resolve().parent
BASE = H.parents[1] / 'phase6'
sys.path.insert(0, str(H / 'tools'))
from kernel import AX, ROOTS, discover, perform

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inventory():
    listed = set()
    for line in (H / 'SHA256SUMS').read_text(encoding='utf8').splitlines():
        checksum, name = line.split('  ', 1)
        p = (H / name).resolve()
        assert H in p.parents and p not in listed and p.is_file(), name
        assert re.fullmatch('[a-f0-9]{64}', checksum) and digest(p) == checksum, name
        listed.add(p)
    assert listed
    record = json.loads((H / 'evidence' / 'lean.json').read_bytes())
    dep = json.loads((H / 'evidence' / 'dependencies.json').read_bytes())
    baseline = json.loads((H / 'evidence' / 'baseline.json').read_bytes())
    assert digest(BASE / 'SHA256SUMS') == baseline['manifest_sha256']
    ref = {n: d for d, n in (r.split('  ', 1) for r in
           (BASE / 'SHA256SUMS').read_text(encoding='utf8').splitlines())}
    for name, want in baseline['files'].items():
        assert BASE in (BASE / name).resolve().parents
        assert ref[name] == want == digest(BASE / name), name
    modules = record['modules']
    assert set(record['allowed_axioms']) == AX
    assert set(dep['named_closures']) == set(record['selected_closure_counts']) == set(ROOTS)
    assert {p.stem for p in (H / 'lean').glob('*.lean')} == {
        m for m, v in modules.items() if not v['base']}
    for m, item in modules.items():
        if item['base']:
            assert baseline['files']['source/lean/'+m+'.lean'] == item['source']
        else:
            p = H / 'lean' / (m+'.lean')
            assert p in listed and digest(p) == item['source'], m
    names, _ = discover(modules)
    assert names.keys() == dep['written'].keys()
    for name, origin in names.items():
        row = dep['written'][name]
        assert all(row[k] == v for k, v in origin.items())
        assert set(row['axioms']) <= AX
        assert set(row['uses']) <= names.keys()
    for root, terms in dep['named_closures'].items():
        queue, seen = [root], set()
        for name in queue:
            if name not in seen:
                seen.add(name)
                queue.extend(dep['written'][name]['uses'])
        assert sorted(seen) == terms
        assert len(terms) == record['selected_closure_counts'][root]
    totals = record['totals']
    assert len(modules) == totals['modules']
    assert len(names) == totals['named'] == totals['public'] + totals['private']
    assert sum(v['kernel_replayed'] for v in modules.values()) == totals['isolated_kernel_replay']
    print('Phase 7B inventory verified:', len(listed), 'files,',
          len(modules), 'modules including imports,', len(names), 'written theorems.', flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--quick', action='store_true', help='inventory only (default)')
    mode.add_argument('--lean', help='rebuild in an empty directory and compare reports')
    args = parser.parse_args()
    inventory()
    if args.lean:
        with tempfile.TemporaryDirectory(prefix='p7b-') as d:
            reports = perform(args.lean, Path(d))
        for name, body in reports.items():
            expected = (H / 'evidence' / name).read_text(encoding='utf8')
            if name.endswith('.json'):
                assert json.loads(expected) == json.loads(body), name + ' report changed'
            else:
                assert body == expected, name + ' statement text changed'
        print('Fresh Lean replay matches the recorded reports.', flush=True)
    else:
        print('Inventory only. Use --lean lean for a fresh proof replay.', flush=True)

if __name__ == '__main__':
    main()
