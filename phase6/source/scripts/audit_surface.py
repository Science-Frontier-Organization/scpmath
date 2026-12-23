"""Signed rotation-system stress tests for Sf4, Sf5, Sf7, Sf8. No dependencies."""
from collections import Counter, defaultdict
from random import Random
import json

SEED = 202612221832


def comps(vertices, edges):
    adj = {v: [] for v in vertices}
    for a, b in edges:
        if a in adj and b in adj:
            adj[a].append(b)
            adj[b].append(a)
    todo = set(adj)
    groups = []
    while todo:
        s = min(todo)
        todo.remove(s)
        layer, c = [s], {s}
        for v in layer:
            for w in adj[v]:
                if w in todo:
                    todo.remove(w)
                    layer.append(w)
                    c.add(w)
        groups.append(c)
    return groups


def canonical(c):
    return min(tuple(seq[i:]+seq[:i]) for seq in (c, c[::-1]) for i in range(len(seq)))


class Map:
    def __init__(self, rot, twist):
        self.rot = rot
        self.twist = twist
        self.pos = {d: (v, i) for v, ds in enumerate(rot) for i, d in enumerate(ds)}
        self.n = len(rot)
        self.m = len(twist)
        assert set(self.pos) == set(range(2*self.m)) and all(rot)
        self.ends = [(self.v(2*e), self.v(2*e+1)) for e in range(self.m)]
        self.cc = comps(range(self.n), self.ends)
        todo = {(d, side) for d in self.pos for side in (0, 1)}
        self.faces = []
        while todo:
            start = min(todo)
            flag, walk = start, []
            while True:
                d, side = flag
                walk.append(d)
                todo.remove(flag)
                opp = (d ^ 1, side ^ 1 ^ twist[d//2])
                todo.remove(opp)
                u, i = self.pos[d ^ 1]
                ds = self.rot[u]
                flag = (ds[(i + (1 if opp[1] else -1)) % len(ds)], opp[1] ^ 1)
                if flag == start:
                    break
            self.faces.append(walk)
        assert sum(map(len, self.faces)) == 2*self.m
        self.h = 2 * len(self.cc) - (self.n-self.m+len(self.faces))
        assert self.h >= 0

    def v(self, d):
        return self.pos[d][0]

    def triangle_data(self):
        edges = list(self.ends)
        tris, attached, height = [], [], [(v, 0) for v in range(self.n)]
        for j, walk in enumerate(self.faces):
            c = self.n + j
            vs = [self.v(d) for d in walk]
            assert len(set(vs)) >= 2
            height.append((min(vs), j+1))
            spokes = list(range(len(edges), len(edges)+len(vs)))
            edges.extend((v, c) for v in vs)
            attached.append(spokes[0])
            for i, d in enumerate(walk):
                assert self.v(d ^ 1) == vs[(i+1) % len(vs)]
                tris.append((d//2, spokes[i], spokes[(i+1)%len(vs)]))
        assert Counter(e for tri in tris for e in tri) == {i: 2 for i in range(len(edges))}
        assert len(height) - len(edges) + len(tris) == 2 - self.h
        return edges, tris, attached, height


def sweep(G):
    edges, tris, _, height = G.triangle_data()
    assert all(a < b for a, b in G.ends)
    rs = Counter()
    for tri in tris:
        a, b, c = sorted({v for e in tri for v in edges[e]}, key=height.__getitem__)
        rs[b] += 1
    ns = len(height)
    assert all(rs[i] % 2 == 0 for i in range(ns))
    assert sum(rs[i]//2-1 for i in range(ns)) == G.h-2
    assert {i for i in range(ns) if not rs[i]} == {0, G.n-1}
    assert sum(n > 2 for n in rs.values()) <= G.h
    special = 0
    length = 0
    prev = []
    done = set()
    for v in sorted(range(ns), key=height.__getitem__):
        done.add(v)
        crossed = {e for e, (a, b) in enumerate(edges) if (a in done) != (b in done)}
        adj = defaultdict(list)
        for t in tris:
            hits = [e for e in t if e in crossed]
            if hits:
                a, b = hits
                adj[a].append(b)
                adj[b].append(a)
        assert set(adj) == crossed and all(len(d) == 2 for d in adj.values())
        now = []
        while crossed:
            x = min(crossed)
            old = None
            cyc = []
            while x in crossed:
                crossed.remove(x)
                if x < G.m:
                    cyc.append(x)
                a, b = adj[x]
                old, x = x, a if a != old else b
            if cyc:
                now.append(list(canonical(cyc)))
        if rs[v] != 2:
            special += 1
        elif v >= G.n:
            assert sorted(prev) == sorted(now)
        else:
            length += 1
            def collapse(cycles, side):
                group = {e for e, uv in enumerate(G.ends) if uv[side] == v}
                assert group
                out, found = [], 0
                for z in cycles:
                    if not set(z) & group:
                        out.append(tuple(z))
                        continue
                    found += 1
                    assert group <= set(z)
                    k = len(group)
                    cuts = [i for i in range(len(z)) if set((z+z)[i:i+k]) == group]
                    assert cuts
                    i = cuts[0]
                    out.append(canonical([-1] + (z+z)[i+k:i+len(z)]))
                assert found == 1
                return sorted(out)
            assert collapse(prev, 1) == collapse(now, 0)
        prev = now
    return length, special-2


def separator(G):
    edges, tris, attached, height = G.triangle_data()
    n, root = len(height), G.n-1
    # Arbitrary real parent choice. Centers attach at the first incidence of each face.
    tree = set(attached)
    for v in range(root):
        tree.add(next(i for i, uv in enumerate(G.ends) if uv[0] == v))
    assert len(tree) == n-1 and len(comps(range(n), (edges[i] for i in tree))) == 1
    par = {}
    for e in tree:
        a, b = edges[e]
        if e in attached:
            par[b] = a
        else:
            par[a] = b
    def path(v):
        t = {v}
        while v != root:
            v = par[v]
            t.add(v)
        return t
    fs = [[] for _ in edges]
    for f, tri in enumerate(tris):
        for e in tri:
            fs[e].append(f)
    links, x = [], set()
    for e, (a, b) in enumerate(fs):
        if e in tree:
            continue
        if any({a, b} <= c for c in comps(range(len(tris)), links)):
            x.add(e)
        else:
            links.append((a, b))
    assert len(x) == G.h and len(links)+1 == len(tris)
    bags = []
    for tri in tris:
        starts = {v for e in set(tri)|x for v in edges[e]}
        assert len(starts) <= 2*G.h + 3
        bags.append(set.union(*(path(v) for v in starts)))
    weights = Counter()
    for v in range(n):
        which = [i for i, bag in enumerate(bags) if v in bag]
        assert len(comps(which, links)) == 1
        if v < root:
            weights[which[0]] += 1
    centroid = next(i for i in range(len(tris))
                    if all(2 * sum(weights[f] for f in c) <= root
                           for c in comps(set(range(len(tris)))-{i}, links)))
    bm = bags[centroid] & set(range(G.n))
    assert all(len(c)*2 <= root for c in comps(set(range(root))-bm, G.ends))
    starts = {v for e in set(tris[centroid])|x for v in edges[e]}
    seeds = sorted({v if v < G.n else par[v] for v in starts})
    label = {}
    for i, v in enumerate(seeds):
        label[v] = i
    for v in range(G.n):
        if v in label:
            for a, b in G.ends:
                if a == v:
                    label[b] = max(label.get(b, -1), label[a])
    assert bm <= label.keys()
    assert all(a not in label or (b in label and label[a] <= label[b]) for a, b in G.ends)
    for i in set(label.values()):
        cls = {v for v in label if label[v] == i} - {root}
        if cls:
            assert cls - {b for a, b in G.ends if a in cls} == {seeds[i]}
    return len(set(range(root))-label.keys()), len(seeds)


def double(G):
    rot = []
    for ds in G.rot:
        for layer in (0, 1):
            rot.append([4*(d//2)+2*(layer ^ ((d & 1)*G.twist[d//2]))+(d & 1)
                        for d in (ds if layer == 0 else ds[::-1])])
    cover = Map(rot, [0]*(2*G.m))
    assert 2*len(G.faces) == len(cover.faces)
    assert cover.h == 2*G.h + 2*len(cover.cc) - 4
    assert all(a//2 == G.ends[e//2][0] and b//2 == G.ends[e//2][1]
               for e, (a, b) in enumerate(cover.ends))
    # Check that projected facial boundary multisets agree including repeated incidences.
    assert Counter(canonical([d//4 for d in f]) for f in cover.faces) == Counter(
        canonical([d//2 for d in f]) for f in G.faces for _ in range(2))
    sink0, sink1 = 2*G.n-2, 2*G.n-1
    rot[sink0].append(4*G.m)
    rot[sink1].append(4*G.m+1)
    new = Map(rot, [0]*(2*G.m+1))
    assert len(new.cc) == 1 and new.h <= 2*G.h
    assert abs(len(new.faces)-len(cover.faces)) == 1
    return len(cover.cc)


def apex(G, rng):
    k = rng.randint(1, G.n)
    chosen = sorted(rng.sample(range(G.n), k))
    rot = [list(ds) for ds in G.rot] + [[]]
    tw = list(G.twist)
    for i, v in enumerate(chosen):
        gap = rng.randrange(len(rot[v]))
        rot[v].insert(gap, 2*(G.m+i))
        rot[-1].append(2*(G.m+i)+1)
        tw.append(rng.randrange(2))
    rng.shuffle(rot[-1])
    plus = Map(rot, tw)
    # Minimize the number of covering faces in the restricted rotation system.
    covers = [{G.v(d) for d in face} & set(chosen) for face in G.faces]
    from itertools import combinations
    width = next(i for i in range(1, len(covers)+1)
                 if any(set.union(*c) == set(chosen) for c in combinations(covers, i)))
    assert width <= 1 + plus.h//2
    return width


def make(rng, n, chain, orient, planar):
    es = [(a, a+1 if chain else rng.randrange(a+1, n)) for a in range(n-1)]
    extra = rng.randrange(n+2)
    for _ in range(extra):
        if planar:
            es.append(rng.choice(es))
        else:
            x, y = sorted(rng.sample(range(n), 2))
            es.append((x, y))
    rot = [[] for _ in range(n)]
    tw = []
    for e, (a, b) in enumerate(es):
        tw.append(0 if orient else rng.randrange(2))
        rot[a].append(2*e)
        rot[b].append(2*e+1)
    if planar:
        for v, ds in enumerate(rot):
            ds.sort(key=lambda d: (es[d//2], (-1 if d%2 else 1)*d))
    else:
        for ds in rot:
            rng.shuffle(ds)
    G = Map(rot, tw)
    if planar:
        assert G.h == 0
    return G


if __name__ == "__main__":
    rng = Random(SEED)
    counts = Counter()
    theta = [[14, 0, 2], [16, 4, 6], [8, 18, 10], [1, 5, 9, 12],
             [3, 13, 11, 7], [15, 17, 19]]
    assert Map(theta, [0]*10).h == 2
    deleted = Map([[d for d in ds if d < 14] for ds in theta[:5]], [0]*7)
    assert deleted.h == 0
    assert all(not {0, 1, 2} <= {deleted.v(d) for d in face} for face in deleted.faces)
    counts["apex_counterexample"] = 1
    for i in range(720):
        st = i%2 == 0
        G = make(rng, rng.randint(2, 12), st, i%3 != 0, i%6 in (1, 4))
        assert len(G.cc) == 1
        counts["maps"] += 1
        counts["planar"] += int(not G.h)
        counts["nonorientable"] += int(double(G) == 1)
        counts["triangular_checks"] += 2*G.m
        counts["multiple_faces_needed_after_apex"] += int(apex(G, rng) > 1)
        a, b = separator(G)
        counts["outside_vertices"] += a
        counts["total_starts"] += b
        if st:
            regular, special = sweep(G)
            counts["single_terminal_pairs"] += 1
            counts["regular_internal_real"] += regular
            counts["exceptional_levels"] += special
    print(json.dumps({"seed": SEED, "Sf4_Sf5_Sf7_Sf8": dict(counts)}, indent=2))
