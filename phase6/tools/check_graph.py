"""Independent read-back of dependency evidence, using reverse reachability propagation."""
from pathlib import Path
from collections import Counter,defaultdict,deque
import json,hashlib,re
D=Path(__file__).resolve().parents[1]

def check():
    if not __debug__:
        raise ValueError('enable assertions')
    raw=(D/'evidence/lean_graph.json').read_bytes()
    info=json.loads(raw)
    g=info['graph']
    meta=info['statements']
    mods=info['modules']
    ns={x['kernel_name']:k for k,x in meta.items()}
    assert len(meta)==len(ns)==652
    declared=set()
    files=sorted((D/'source/lean').glob('*.lean'))+sorted((D/'formal').glob('*.lean'))
    assert len(files)==53
    # This second enumerator uses complete source tokens, not a name-prefix match.
    by_line={(x['module'],x['line']):k for k,x in meta.items()}
    assert len(by_line)==len(meta)
    for p in files:
        b=p.read_bytes()
        assert hashlib.sha256(b).hexdigest()==mods[p.stem]['sha256']
        lines=b.decode('utf-8-sig').splitlines()
        for i,line in enumerate(lines,1):
            t=line.split()
            if not t:continue
            while t and t[0] in ('@[simp]','private','protected'):
                t=t[1:]
            if not t or t[0] not in ('theorem','lemma'):continue
            n=by_line[p.stem,i]
            assert n.endswith('.'+t[1]) and n not in declared
            assert meta[n]['private']==('private' in line.split()[:3])
            declared.add(n)
    assert declared==set(meta)
    allowed={'Classical.choice','Quot.sound','propext'}
    excluded={n for n,d in g.items() if set(d['axioms'])-allowed}
    assert excluded==set(info['local_constants_outside_allowed'])
    assert all(not g[n]['theorem'] for n in excluded)
    incoming=defaultdict(set)
    for n,d in g.items():
        assert set(d['type'])<=set(d['deps'])
        for k in d['deps']:incoming[k].add(n)
    missing=set(incoming)-g.keys()
    assert missing==set(info['missing_module_entries'])
    # A reverse search should never take any suspect or absent constant to a written root.
    seen=excluded|missing
    queue=deque(seen)
    while queue:
        node=queue.popleft()
        for nxt in incoming[node]:
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    assert not seen.intersection(ns)
    # Propagate all source declaration bits along the reverse edges to a fixed point.
    names=sorted(ns)
    mask={k:1<<j for j,k in enumerate(names)}
    queue=deque(names)
    while queue:
        n=queue.popleft()
        for parent in incoming[n]:
            x=mask.get(parent,0)
            y=x|mask[n]
            if y!=x:
                mask[parent]=y
                queue.append(parent)
    rank={ns[n]:i for i,n in enumerate(names)}
    hist=Counter()
    for k,n in ns.items():
        r=g[k]
        entry=meta[n]
        assert r['theorem'] and r['mod']==entry['module']
        assert r['axioms']==entry['axioms'] and set(r['axioms'])<=allowed
        assert mask[k]==sum(1<<rank[x] for x in entry['named_closure'])
        hist[' + '.join(sorted(entry['axioms'])) or 'none']+=1
    assert dict(hist)==info['axiom_sets']
    return dict(report_sha256=hashlib.sha256(raw).hexdigest(),files=len(files),
                matched_closures=len(ns),excluded=len(excluded),missing=len(missing),
                suspect_or_missing_to_source_theorem=len(seen.intersection(ns)),
                assertion='graph consistency only, separate from the compiler rebuild')

if __name__=='__main__':print(json.dumps(check(),sort_keys=True,indent=2))
