"""Exact finite samplers with a supplied uniform randrange source.
Only positive data are sampled. Tests use a seeded PRNG, not a proof of uniformity.
All graph labels in this module are zero based. No third-party requirements.
"""
from itertools import product
from math import comb, isqrt


def perm(n, rng):
    out = list(range(n))
    for i in range(n-1, 0, -1):
        j = rng.randrange(i+1)
        out[i], out[j] = out[j], out[i]
    return out


def odd_matching(n, rng, bipartite=False):
    """Number of vertices is 2n. A tuple lists exactly the present edges."""
    if bipartite:
        return tuple((i, n+j) for i, j in enumerate(perm(n, rng)))
    a = perm(2*n, rng)
    return tuple((a[i], a[i+1]) for i in range(0, 2*n, 2))


def balanced_cut(m, D, rng):
    """Return 1-positions as (u,v,slot) with u<v, terminals 0,m-1."""
    if m < 2 or m % 2 or D < 1:
        raise ValueError('m must be even, D positive')
    left = {0} | {1+i for i in perm(m-2, rng)[:m//2-1]}
    return tuple((u, v, rng.randrange(D)) for u in range(m) for v in range(u+1, m)
                 if (u in left) != (v in left))


def cut_parameters(M):
    L = (M+1).bit_length()
    k = (1+isqrt(L-1)) * (L+1).bit_length()
    m = 1 << k
    return m, M // comb(m, 2)


def torus(r, steps=None):
    """GP graph, with all and only ancestors of an origin in the final layer.
    Each row is the tuple of predecessor indices in topological order.
    """
    if r < 3 or r % 2 == 0:
        raise ValueError('odd r >= 3')
    steps = r**3 if steps is None else steps
    def preds(v):
        for i, sign in product(range(3), (-1, 1)):
            yield tuple((c+sign) % r if j == i else c for j, c in enumerate(v))
    layers = [{(0, 0, 0)}]
    for _ in range(steps):
        layers.append({p for v in layers[-1] for p in preds(v)})
    rows, ids = [], {}
    for layer, pts in enumerate(reversed(layers)):
        new = {}
        for v in sorted(pts):
            new[v] = len(rows)
            rows.append(tuple(ids[p] for p in preds(v)) if layer else ())
        ids = new
    return rows


def encode(digits, k):
    z = 0
    for d in digits:
        z = z*k + d
    return z


def layout(parents, k=4):
    """Return b and exact gate count for a fan-in two, left-fold implementation."""
    b, s = k, 2*k-1
    for row in parents:
        a = k**len(row)
        b += k*a
        s += k * (len(row)*a + a-1)
    return b, s


def tables(parents, values, k=4):
    offset = 0
    for v, row in enumerate(parents):
        yield offset + encode([values[u] for u in row]+[values[v]], k)
        offset += k**(len(row)+1)
    yield offset+values[-1]


def gates(parents, k=4):
    """Gate IDs are b,b+1,... . The last is the output. Each row is (op,a,b)."""
    b, _ = layout(parents, k)
    nxt, off, prev = b, 0, []
    for row in parents:
        out = []
        for c in range(k):
            result = None
            for ds in product(range(k), repeat=len(row)):
                p = off+encode((*ds,c), k)
                for u, d in zip(row, ds):
                    yield 'and', p, prev[u][d]
                    p, nxt = nxt, nxt+1
                if result is None:
                    result = p
                else:
                    yield 'or', result, p
                    result, nxt = nxt, nxt+1
            out.append(result)
        off += k**(len(row)+1)
        prev.append(out)
    for c in range(k):
        yield 'and', prev[-1][c], off+c
        if c:
            yield 'or', result, nxt
            nxt += 1
        result, nxt = nxt, nxt+1
    if nxt != b+layout(parents,k)[1]:
        raise AssertionError("inconsistent layout")


def widths(N, b, s):
    if N < 4*(b+s+2) or N < 8*b:
        raise ValueError('N too small for the stated sufficient bound')
    return (1 << ((N//4).bit_length()-1),
            1 << ((N//(4*b)).bit_length()-1))


def free(N, b, s, active, rng):
    """Yield the selected free triples; inactive blocks are all zero."""
    t, u = widths(N,b,s)
    for i in active:
        yield 1+rng.randrange(t), 1+t+rng.randrange(t), 1+2*t+i*u+rng.randrange(u)


def fixed(N, b, s, gate_rows):
    """Stream the deterministic 1s of P1. Source is 0; sink N-1."""
    t, u = widths(N,b,s)
    v = 1 + 2*t + b*u
    for j in range(1, 1+2*t):
        yield 0, 0, j
    for i in range(b):
        for r in range(u):
            j = 1+2*t+i*u+r
            yield j, j, v+i
    count = 0
    for count, (op, a, c) in enumerate(gate_rows, 1):
        z = v+b+count-1
        if op == 'and':
            yield v+a, v+c, z
        elif op == 'or':
            yield v+a, v+a, z
            if a != c:
                yield v+c, v+c, z
        else:
            raise ValueError(op)
    if count != s:
        raise AssertionError('wrong gate count')
    yield v+b+s-1, v+b+s-1, N-1


def packed_ones(N, r, rng, *, selected_only=False):
    """P2 sparse positive sample. The asymptotic construction has large constants.
    Setting selected_only skips the deterministic O(N) stream of fixed rules.
    """
    rows = torus(r)
    b, s = layout(rows)
    a = [rng.randrange(4) for _ in rows]
    yield from free(N, b, s, tables(rows, a), rng)
    if not selected_only:
        yield from fixed(N, b, s, gates(rows))

# ---------- L2-L5, the explicit linear lower bound ----------
def mgg(side, power=64):
    """Support of the lazy Margulis--Gabber--Galil walk. Core IDs 1..side**2."""
    if side < 1 or power < 0:
        raise ValueError("invalid parameters")
    m = side*side
    def next_set(u):
        x, y = divmod(u, side)
        for s in (-1, 1):
            for i in range(2):
                yield (x+s*(2*y+i)) % side * side+y
                yield x*side+(y+s*(2*x+i)) % side
    adj = [set(next_set(u)) for u in range(m)]
    for u in range(m):
        reached, frontier = {u}, {u}
        for _ in range(power):
            frontier = {z for v in frontier for z in adj[v]} - reached
            if not frontier:
                break
            reached.update(frontier)
        for v in sorted(reached):
            if v > u:
                yield 1+u, 1+v


def hub_edges(m, core):
    """Return ordered edge list. Terminals 0,m+1. Edge bit 1 means deletion."""
    return sorted(set(core) | {(0,m+1)} | {(0,v) for v in range(1,m+1)}
                  | {(v,m+1) for v in range(1,m+1)})


def cut_active(bits, edges):
    colors = [0, *bits, 1]
    return [i for i,(a,b) in enumerate(edges) if colors[a]!=colors[b]]


def cut_circuit(m, edges, rounds=None):
    """P_i(v) = no residual walk of length <= i from v to t.
    Constants are propagated using type checks, since True equals integer 1.
    """
    V, b = m+2, len(edges)
    if rounds is None:
        rounds = V-1
    adj = [[] for _ in range(V)]
    for j,(a,c) in enumerate(edges):
        adj[a].append((c,j))
        adj[c].append((a,j))
    rows = []
    def make(op, u, v):
        if type(u) is bool:
            if op=='and':
                return v if u else False
            return True if u else v
        if type(v) is bool:
            return make(op, v, u)
        if u == v:
            return u
        rows.append((op,u,v))
        return b+len(rows)-1
    cur = [True]*(V-1)+[False]
    for _ in range(rounds):
        prev = cur
        cur = list(prev)
        for u in range(V):
            for v,j in adj[u]:
                cur[u] = make('and',cur[u],make('or',j,prev[v]))
    if type(cur[0]) is bool:
        raise ValueError("constant output")
    if not rows or cur[0]!=b+len(rows)-1:
        rows.append(('or',cur[0],cur[0]))
    assert len(rows)<=4*b*rounds+1
    return rows


def select_linear(N, for_relgen=True, power=64):
    """Choose first-fit doubling scale from below using actual graph sizes.
    This replaces huge sufficient constants without altering the asymptotics.
    Returns number of core vertices and list of edges.
    """
    side, saved = 1, None
    while True:
        m = side*side
        edges = hub_edges(m, mgg(side,power))
        b = len(edges)
        need = max(4*(b+4*b*(m+1)+3),8*b) if for_relgen else b
        if need>N:
            break
        saved = (m,edges)
        side *= 2
    if saved is None:
        raise ValueError("N too small")
    return saved


def linear_cut_sample(M, rng):
    m,edges = select_linear(M,False)
    return cut_active([rng.randrange(2) for _ in range(m)],edges)


def linear_relgen_sample(N, rng, *, selected_only=False):
    """L5 with the dyadic doubling variant, IDs 0 through N-1."""
    m,edges = select_linear(N)
    gate_rows = cut_circuit(m,edges)
    active = cut_active([rng.randrange(2) for _ in range(m)],edges)
    b,s = len(edges),len(gate_rows)
    yield from free(N,b,s,active,rng)
    if not selected_only:
        yield from fixed(N,b,s,gate_rows)
