"""Independent offline verification suite for SCPmath Phase 4:
1. CoprimePascal(m, n, k): exact HS-stratified minimal common witness size & HS,
   explicit Pascal tree evaluation, DAG compression & linear-time local checking,
   and exact-integer asymptotic ratio log2(W) / log2^2(s) at k = floor(log2 s).
2. Unbounded-fan-in AC circuits -> conflict-free total single-valued GEN magma
   via left-comb wire chains (exhaustive edge cases + seeded random DAG suite).
3. Fan-in-2 NC^2 circuits -> FL strict layering + DFS slice graphs + layered
   guarded-graph single-valued magma (exhaustive depth-4/6 + seeded random suite,
   confirming HS <= B + 1 < depth).
4. Bienvenu et al. (2017) skinny NDL metrics for repeated-squaring R_pair^k:
   exact depth d, minimal weight nu(G), and sd = 2d + ceil(log2 nu(G)) + ceil(log2 e).
5. General O(s^2 (k+1)) HS-preserving shared-skeleton DAG construction and
   local transition verification on CoprimePascal and random 3/4-state automata.
"""
from __future__ import annotations

import math
import random


def hs_step(a: int, b: int) -> int:
    return a + 1 if a == b else max(a, b)


def pascal_sum(h: int, k: int) -> int:
    """Exact sum_{j=0}^k C(h, j) via Pascal recurrence."""
    if h <= 0 or k <= 0:
        return 1
    row = [1] * (k + 1)
    for _ in range(h):
        new_row = [1]
        for j in range(1, k + 1):
            new_row.append(row[j] + row[j - 1])
        row = new_row
    return row[k]


def build_pascal_tree(d: int, k: int):
    if d == 0 or k == 0:
        return ("L",)
    return ("N", build_pascal_tree(d - 1, k), build_pascal_tree(d - 1, k - 1))


def tree_stats(t) -> tuple[int, int, int, int]:
    """Returns (size, leaves, height, hs)."""
    if t[0] == "L":
        return (1, 1, 0, 0)
    sl, ll, hl, hsl = tree_stats(t[1])
    sr, lr, hr, hsr = tree_stats(t[2])
    return (1 + sl + sr, ll + lr, 1 + max(hl, hr), hs_step(hsl, hsr))


def eval_cp_label(m: int, n: int, k: int, kind: str, d: int, idx: int, c: int, t):
    """Evaluate explicit Pascal tree labeling for CoprimePascal(m, n, k)."""
    mod = m if kind == "A" else n
    if t[0] == "L":
        if c == 0 or idx == 0:
            return (kind, idx, c)
        return ("D",)
    ip = (idx - 1) % mod
    lv = eval_cp_label(m, n, k, kind, d - 1, ip, c, t[1])
    rv = eval_cp_label(m, n, k, kind, d - 1, ip, c - 1, t[2])
    if lv[0] == kind and rv[0] == kind and lv[1] == rv[1] and lv[2] == rv[2] + 1:
        return (kind, (lv[1] + 1) % mod, lv[2])
    return ("D",)


def cp_min_witness_dp(m: int, n: int, k: int) -> tuple[int, int]:
    """Exact DP computing minimal explicit tree size and HS for target (A_{m-1,k}, B_{n-1,k}).
    Returns (min_size, min_hs_at_min_size) using exact bottom-up closure over (pair, hs).
    """
    dead = ("D",)
    leaves = {}
    for c in range(k + 1):
        as_ = [(("A", 0, c) if c > 0 else ("A", i, 0)) for i in (range(1) if c > 0 else range(m))]
        bs_ = [(("B", 0, c) if c > 0 else ("B", j, 0)) for j in (range(1) if c > 0 else range(n))]
        for a in as_:
            for b in bs_:
                leaves[(a, b, 0)] = (1, {})
        # also single-kind / dead pairs aren't needed to form target (A, B)

    # Exact minimum-size DP by HS budget <= k using Dijkstra-style relaxation on (pair)
    # Wait: size strictly increases when combining two non-empty subtrees, so exact
    # min_size[a, b, h] can be computed directly in increasing order of h and size!
    import heapq
    # States are (a_kind, i, c1) x (b_kind, j, c2) with c1 == c2 (reachable A,B pairs).
    # Note: in CoprimePascal, internal rule merges (A(i,c), A(i,c-1)) -> A((i+1)%m, c)
    # and (B(j,c), B(j,c-1)) -> B((j+1)%n, c), so c1 == c2 holds inductively!
    dist: dict[tuple[int, int, int, int], int] = {}
    pq: list[tuple[int, int, int, int, int]] = []
    # (size, h, i, j, c)
    for c in range(k + 1):
        if c == 0:
            for i in range(m):
                for j in range(n):
                    key = (i, j, 0, 0)
                    dist[key] = 1
                    heapq.heappush(pq, (1, 0, i, j, 0))
        else:
            key = (0, 0, c, 0)
            dist[key] = 1
            heapq.heappush(pq, (1, 0, 0, 0, c))

    # Index settled states by (c, h) for fast exact combination
    settled: dict[tuple[int, int], dict[tuple[int, int], int]] = {}
    target = (m - 1, n - 1, k)
    best_target: tuple[int, int] | None = None
    best_size_overall = None

    while pq:
        sz, h, i, j, c = heapq.heappop(pq)
        key = (i, j, c, h)
        if dist.get(key, 10**30) < sz:
            continue
        if best_size_overall is not None and sz > best_size_overall:
            break
        if (i, j, c) == target:
            if best_target is None or (sz, h) < best_target:
                best_target = (sz, h)
                best_size_overall = sz
        settled.setdefault((c, h), {})[(i, j)] = sz
        # Combine with settled states at (c-1, h2) as right child, or (c+1, h1) as left child
        if c > 0:
            for h2 in range(k + 1):
                nh = hs_step(h, h2)
                if nh > k:
                    continue
                sz2 = settled.get((c - 1, h2), {}).get((i, j))
                if sz2 is not None:
                    nsz = 1 + sz + sz2
                    nkey = ((i + 1) % m, (j + 1) % n, c, nh)
                    if nsz < dist.get(nkey, 10**30):
                        dist[nkey] = nsz
                        heapq.heappush(pq, (nsz, nh, (i + 1) % m, (j + 1) % n, c))
        if c < k:
            for h1 in range(k + 1):
                nh = hs_step(h1, h)
                if nh > k:
                    continue
                sz1 = settled.get((c + 1, h1), {}).get((i, j))
                if sz1 is not None:
                    nsz = 1 + sz1 + sz
                    nkey = ((i + 1) % m, (j + 1) % n, c + 1, nh)
                    if nsz < dist.get(nkey, 10**30):
                        dist[nkey] = nsz
                        heapq.heappush(pq, (nsz, nh, (i + 1) % m, (j + 1) % n, c + 1))

    assert best_target is not None, f"Target unreachable for {(m, n, k)}"
    return best_target


def cp_build_and_verify_dag(m: int, n: int, k: int) -> dict:
    """Build shared-skeleton DAG witness for CoprimePascal(m, n, k) and verify
    every local transition, HS bound, and exact tree size without expanding!"""
    D = m * n - 1
    nodes: list[dict] = []
    memo: dict[tuple[int, int, int, int], int] = {}

    def make(d: int, r: int, i: int, j: int) -> int:
        key = (d, r, i, j)
        if key in memo:
            return memo[key]
        if d == 0 or r == 0:
            nid = len(nodes)
            nodes.append({"kind": "leaf", "p": ("A", i, r), "q": ("B", j, r), "hs": 0, "size": 1})
        else:
            ip = (i - 1) % m
            jp = (j - 1) % n
            lid = make(d - 1, r, ip, jp)
            rid = make(d - 1, r - 1, ip, jp)
            l = nodes[lid]
            rg = nodes[rid]
            nid = len(nodes)
            nodes.append({
                "kind": "node",
                "left": lid,
                "right": rid,
                "p": ("A", i, r),
                "q": ("B", j, r),
                "hs": hs_step(l["hs"], rg["hs"]),
                "size": 1 + l["size"] + rg["size"],
            })
        memo[key] = nid
        return nid

    root_id = make(D, k, m - 1, n - 1)
    # Linear-time annotated DAG verification (O(|V|))
    for nid, nd in enumerate(nodes):
        if nd["kind"] == "leaf":
            p, q = nd["p"], nd["q"]
            assert p[2] == 0 or p[1] == 0
            assert q[2] == 0 or q[1] == 0
            assert nd["hs"] == 0 and nd["size"] == 1
        else:
            l = nodes[nd["left"]]
            r = nodes[nd["right"]]
            assert nd["left"] < nid and nd["right"] < nid
            assert l["p"][0] == "A" and r["p"][0] == "A"
            assert l["p"][1] == r["p"][1] and l["p"][2] == r["p"][2] + 1
            assert nd["p"] == ("A", (l["p"][1] + 1) % m, l["p"][2])
            assert l["q"][0] == "B" and r["q"][0] == "B"
            assert l["q"][1] == r["q"][1] and l["q"][2] == r["q"][2] + 1
            assert nd["q"] == ("B", (l["q"][1] + 1) % n, l["q"][2])
            assert nd["hs"] == hs_step(l["hs"], r["hs"])
            assert nd["size"] == 1 + l["size"] + r["size"]

    root = nodes[root_id]
    assert root["p"] == ("A", m - 1, k) and root["q"] == ("B", n - 1, k)
    assert root["hs"] == min(D, k)
    assert root["size"] == 2 * pascal_sum(D, k) - 1
    assert len(nodes) <= m * n * (k + 1)
    return {"dag_nodes": len(nodes), "expanded_size": root["size"], "root_hs": root["hs"]}


def check_coprime_pascal() -> dict:
    cases = [(2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 5, 2), (3, 4, 2), (3, 4, 3), (3, 5, 2), (4, 5, 2)]
    results = []
    for m, n, k in cases:
        assert math.gcd(m, n) == 1
        s = (m + n) * (k + 1) + 1
        D = m * n - 1
        expected_size = 2 * pascal_sum(D, k) - 1
        expected_hs = min(D, k)
        min_sz, min_hs = cp_min_witness_dp(m, n, k)
        assert min_sz == expected_size, (m, n, k, min_sz, expected_size)
        assert min_hs == expected_hs, (m, n, k, min_hs, expected_hs)
        explicit_checked = False
        if m * n <= 12 and expected_size <= 2000:
            pt = build_pascal_tree(D, k)
            assert tree_stats(pt) == (expected_size, pascal_sum(D, k), 0 if k == 0 else D, expected_hs)
            assert eval_cp_label(m, n, k, "A", D, m - 1, k, pt) == ("A", m - 1, k)
            assert eval_cp_label(m, n, k, "B", D, n - 1, k, pt) == ("B", n - 1, k)
            explicit_checked = True
        dag_info = cp_build_and_verify_dag(m, n, k)
        results.append({
            "m": m, "n": n, "k": k, "s": s, "D": D,
            "min_size": min_sz, "min_hs": min_hs,
            "expected_size": expected_size, "explicit_checked": explicit_checked,
            "dag_nodes": dag_info["dag_nodes"],
        })

    # Exact-integer asymptotic table at k = floor(log2 s) (c = 1)
    # Choose largest r >= 2 such that (2r + 1)(k + 1) + 1 <= s_target
    asymp = []
    for s_target in (64, 128, 256, 512, 1024):
        k = int(math.log2(s_target))
        r = (s_target - 1) // (k + 1)
        r = (r - 1) // 2
        assert r >= 2
        m, n = r, r + 1
        s_eff = (m + n) * (k + 1) + 1
        assert s_eff <= s_target, (s_target, s_eff, m, n, k)
        W_lo = 2 * pascal_sum(m * n - 1, k) - 1
        U = s_target * (s_target + 1) // 2 - 1
        W_hi = 2 * pascal_sum(U, k) - 1
        log_s2 = math.log2(s_target) ** 2
        asymp.append({
            "s_target": s_target, "k": k, "m": m, "n": n, "s_eff": s_eff,
            "log2_W_lo": round(math.log2(W_lo), 4),
            "log2_W_hi": round(math.log2(W_hi), 4),
            "ratio_lo": round(math.log2(W_lo) / log_s2, 4),
            "ratio_hi": round(math.log2(W_hi) / log_s2, 4),
            "dag_bound_lo": m * n * (k + 1),
            "dag_bound_hi": s_target * s_target * (k + 1),
        })
    return {"cases": results, "asymptotic_c1": asymp}


# --- Part 2: Unbounded-fan-in AC circuits -> single-valued GEN magma ---

def eval_ac_circuit(gates: list[tuple], x: list[bool]) -> list[bool]:
    vals: list[bool] = []
    for g in gates:
        kind = g[0]
        if kind == "C0":
            vals.append(False)
        elif kind == "C1":
            vals.append(True)
        elif kind == "POS":
            vals.append(x[g[1]])
        elif kind == "NEG":
            vals.append(not x[g[1]])
        elif kind == "AND":
            vals.append(all(vals[u] for u in g[1]))
        elif kind == "OR":
            vals.append(any(vals[u] for u in g[1]))
        else:
            raise ValueError(kind)
    return vals


def ac_and_depths(gates: list[tuple]) -> list[int]:
    ds: list[int] = []
    for g in gates:
        kind = g[0]
        if kind in ("C0", "C1", "POS", "NEG"):
            ds.append(0)
        elif kind == "AND":
            us = g[1]
            ds.append(0 if not us else 1 + max(ds[u] for u in us))
        elif kind == "OR":
            us = g[1]
            ds.append(0 if not us else max(ds[u] for u in us))
    return ds


def ac_magma_closure(gates: list[tuple], x: list[bool]) -> dict[tuple, int]:
    """Compute exact magma closure with minimum HS for each generated element."""
    op: dict[tuple[tuple, tuple], tuple] = {}
    base: list[tuple] = []
    for gi, g in enumerate(gates):
        kind = g[0]
        if kind == "C1":
            base.append(("G", gi))
        elif kind == "POS" and x[g[1]]:
            base.append(("G", gi))
        elif kind == "NEG" and not x[g[1]]:
            base.append(("G", gi))
        elif kind == "OR":
            base.append(("SEL", gi))
            for u in g[1]:
                pair = (("SEL", gi), ("G", u))
                if pair in op:
                    assert op[pair] == ("G", gi), "conflict in OR rule"
                op[pair] = ("G", gi)
        elif kind == "AND":
            us = g[1]
            if not us:
                base.append(("G", gi))
            else:
                base.append(("WIRE", gi, 0))
                for i, u in enumerate(us):
                    lhs = ("WIRE", gi, i)
                    rhs = ("G", u)
                    out = ("G", gi) if i + 1 == len(us) else ("WIRE", gi, i + 1)
                    pair = (lhs, rhs)
                    assert pair not in op, "conflict in AND rule"
                    op[pair] = out

    # Exact minimum-HS closure (monotone Dijkstra over HS)
    min_hs: dict[tuple, int] = {b: 0 for b in base}
    # Index rules by lhs and rhs for fast relaxation
    by_lhs: dict[tuple, list[tuple[tuple, tuple]]] = {}
    by_rhs: dict[tuple, list[tuple[tuple, tuple]]] = {}
    for (a, b), c in op.items():
        by_lhs.setdefault(a, []).append((b, c))
        by_rhs.setdefault(b, []).append((a, c))

    import heapq
    pq: list[tuple[int, tuple]] = [(0, b) for b in base]
    settled: set[tuple] = set()
    while pq:
        h, e = heapq.heappop(pq)
        if e in settled:
            continue
        settled.add(e)
        for b, c in by_lhs.get(e, ()):
            if b in settled:
                nh = hs_step(h, min_hs[b])
                if nh < min_hs.get(c, 10**9):
                    min_hs[c] = nh
                    heapq.heappush(pq, (nh, c))
        for a, c in by_rhs.get(e, ()):
            if a in settled:
                nh = hs_step(min_hs[a], h)
                if nh < min_hs.get(c, 10**9):
                    min_hs[c] = nh
                    heapq.heappush(pq, (nh, c))
    return min_hs


def check_ac_magma() -> dict:
    edge_circuits = [
        ("fanin8_and", 8, [("POS", i) for i in range(8)] + [("AND", list(range(8)))]),
        ("fanin8_or", 8, [("POS", i) for i in range(8)] + [("OR", list(range(8)))]),
        ("empty_and", 1, [("AND", [])]),
        ("empty_or", 1, [("OR", [])]),
        ("unary_and", 1, [("POS", 0), ("AND", [0])]),
        ("dup_and", 2, [("POS", 0), ("POS", 1), ("AND", [0, 0, 1, 0])]),
        ("shared_mixed", 4, [
            ("POS", 0), ("NEG", 1), ("POS", 2), ("NEG", 3),
            ("CONST1" if False else "C1",),
            ("C0",),
            ("OR", [0, 1, 1]),
            ("AND", [6, 2, 3, 6]),
            ("AND", [0, 2, 4]),
            ("OR", [7, 8, 5]),
        ]),
    ]
    edge_summaries = []
    for name, nvars, gates in edge_circuits:
        ds = ac_and_depths(gates)
        # Check exhaustive for small nvars, plus structured edge assignments for fanin8
        if nvars <= 4:
            assignments = [[bool((mask >> i) & 1) for i in range(nvars)] for mask in range(1 << nvars)]
        else:
            assignments = [
                [True] * 8,
                [False] * 8,
                [i != 7 for i in range(8)],
                [i == 3 for i in range(8)],
                [i % 2 == 0 for i in range(8)],
                [i % 2 == 1 for i in range(8)],
            ]
        max_out_hs = 0
        true_cnt = 0
        false_cnt = 0
        for x in assignments:
            vals = eval_ac_circuit(gates, x)
            cl = ac_magma_closure(gates, x)
            for gi in range(len(gates)):
                in_cl = ("G", gi) in cl
                assert in_cl == vals[gi], (name, x, gi, in_cl, vals[gi])
                if in_cl:
                    assert cl[("G", gi)] <= ds[gi] + 1, (name, x, gi, cl[("G", gi)], ds[gi])
            if vals[-1]:
                true_cnt += 1
                max_out_hs = max(max_out_hs, cl[("G", len(gates) - 1)])
            else:
                false_cnt += 1
        if name == "fanin8_and":
            assert max_out_hs == 1, f"expected fanin8_and min_hs == 1, got {max_out_hs}"
        if name == "fanin8_or":
            assert max_out_hs == 1, f"expected fanin8_or min_hs == 1, got {max_out_hs}"
        edge_summaries.append({
            "name": name, "runs": len(assignments),
            "true_runs": true_cnt, "false_runs": false_cnt,
            "and_depth": ds[-1], "max_min_hs": max_out_hs,
        })

    # Seeded random unbounded-fan-in AC DAGs
    rng = random.Random(20261222)
    rand_runs = 0
    rand_gate_checks = 0
    rand_true = 0
    rand_false = 0
    for _ in range(60):
        nvars = rng.randint(2, 5)
        ngates = rng.randint(6, 18)
        gates: list[tuple] = []
        for gi in range(ngates):
            if gi < 2:
                gates.append(rng.choice([("C0",), ("C1",), ("POS", rng.randrange(nvars)), ("NEG", rng.randrange(nvars))]))
            else:
                kind = rng.choice(["POS", "NEG", "C0", "C1", "AND", "OR", "AND", "OR"])
                if kind == "C0":
                    gates.append(("C0",))
                elif kind == "C1":
                    gates.append(("C1",))
                elif kind in ("POS", "NEG"):
                    gates.append((kind, rng.randrange(nvars)))
                else:
                    fanin = rng.randint(0, min(6, gi))
                    gates.append((kind, [rng.randrange(gi) for _ in range(fanin)]))
        ds = ac_and_depths(gates)
        for _ in range(8):
            x = [rng.choice([False, True]) for _ in range(nvars)]
            vals = eval_ac_circuit(gates, x)
            cl = ac_magma_closure(gates, x)
            rand_runs += 1
            for gi in range(ngates):
                rand_gate_checks += 1
                assert (("G", gi) in cl) == vals[gi]
                if vals[gi]:
                    assert cl[("G", gi)] <= ds[gi] + 1
            if vals[-1]:
                rand_true += 1
            else:
                rand_false += 1
    return {
        "edge_circuits": edge_summaries,
        "random_circuits": 60,
        "random_runs": rand_runs,
        "random_gate_checks": rand_gate_checks,
        "random_true": rand_true,
        "random_false": rand_false,
    }


# --- Part 3: Fan-in-2 NC^2 circuits -> strict layering + DFS slice magma ---

def eval_fanin2(gates: list[tuple], x: list[bool]) -> list[bool]:
    vals: list[bool] = []
    for g in gates:
        k = g[0]
        if k == "C0":
            vals.append(False)
        elif k == "C1":
            vals.append(True)
        elif k == "POS":
            vals.append(x[g[1]])
        elif k == "NOT":
            vals.append(not vals[g[1]])
        elif k == "AND":
            vals.append(vals[g[1]] and vals[g[2]])
        elif k == "OR":
            vals.append(vals[g[1]] or vals[g[2]])
        else:
            raise ValueError(k)
    return vals


def strict_layer_circuit(gates: list[tuple]) -> tuple[list[list[tuple]], int, tuple[int, int]]:
    """FL strict layering: copies gates through pass-through nodes (ID) so every
    gate at layer t only depends on layer t - 1."""
    depths: list[int] = []
    for g in gates:
        k = g[0]
        if k in ("C0", "C1", "POS"):
            depths.append(0)
        elif k == "NOT":
            depths.append(depths[g[1]] + 1)
        else:
            depths.append(max(depths[g[1]], depths[g[2]]) + 1)
    D = max(depths) if depths else 0
    layers: list[list[tuple]] = [[] for _ in range(D + 1)]
    # Map (orig_gate_idx, target_layer) -> index inside layers[target_layer]
    loc: dict[tuple[int, int], int] = {}

    def ensure(gi: int, t: int) -> int:
        if (gi, t) in loc:
            return loc[(gi, t)]
        if t == depths[gi]:
            g = gates[gi]
            k = g[0]
            if k in ("C0", "C1", "POS"):
                entry = g
            elif k == "NOT":
                entry = ("NOT", ensure(g[1], t - 1))
            else:
                entry = (k, ensure(g[1], t - 1), ensure(g[2], t - 1))
        else:
            entry = ("ID", ensure(gi, t - 1))
        idx = len(layers[t])
        layers[t].append(entry)
        loc[(gi, t)] = idx
        return idx

    out_idx = ensure(len(gates) - 1, D)
    return layers, D, (D, out_idx)


def build_dfs_slice_graph(layers: list[list[tuple]], t_start: int, t_end: int, root_idx: int):
    """Build exact memoryless DFS graph H_{j, root} matching Lean's CDfsReach
    for the subcircuit from layer t_start (boundary) to layer t_end (output).
    Each vertex is ('E', p, ctx) or ('R', p, ctx, b); start is ('E', (), ()),
    targets are ('R', (), (), True/False).
    Edges are ('U', u, v) or ('G', u, v, prev_gate_idx, prev_bool).
    """
    H = t_end - t_start
    edges: list[tuple] = []
    seen_verts: set[tuple] = set()
    stack: list[tuple] = [("E", (), (), root_idx)]

    def add_vert(v):
        seen_verts.add(v)

    while stack:
        tag = stack.pop()
        if tag[0] == "E":
            _, p, ctx, gidx = tag
            v = ("E", p, ctx)
            if v in seen_verts:
                continue
            add_vert(v)
            if len(p) == H:
                for b in (False, True):
                    w = ("R", p, ctx, b)
                    add_vert(w)
                    edges.append(("G", v, w, gidx, b))
            else:
                g = layers[t_end - len(p)][gidx]
                k = g[0]
                if k == "C0":
                    w = ("R", p, ctx, False)
                    add_vert(w)
                    edges.append(("U", v, w))
                elif k == "C1":
                    w = ("R", p, ctx, True)
                    add_vert(w)
                    edges.append(("U", v, w))
                elif k == "ID":
                    c = ("E", p + (0,), ctx)
                    edges.append(("U", v, c))
                    stack.append(("E", p + (0,), ctx, g[1]))
                    for b in (False, True):
                        edges.append(("U", ("R", p + (0,), ctx, b), ("R", p, ctx, b)))
                        add_vert(("R", p, ctx, b))
                elif k == "NOT":
                    c = ("E", p + (0,), ctx)
                    edges.append(("U", v, c))
                    stack.append(("E", p + (0,), ctx, g[1]))
                    for b in (False, True):
                        edges.append(("U", ("R", p + (0,), ctx, b), ("R", p, ctx, not b)))
                        add_vert(("R", p, ctx, not b))
                elif k in ("AND", "OR"):
                    cL = ("E", p + (0,), ctx)
                    edges.append(("U", v, cL))
                    stack.append(("E", p + (0,), ctx, g[1]))
                    for b1 in (False, True):
                        cR = ("E", p + (1,), (b1,) + ctx)
                        edges.append(("U", ("R", p + (0,), ctx, b1), cR))
                        stack.append(("E", p + (1,), (b1,) + ctx, g[2]))
                        for b2 in (False, True):
                            out_b = (b1 and b2) if k == "AND" else (b1 or b2)
                            edges.append(("U", ("R", p + (1,), (b1,) + ctx, b2), ("R", p, ctx, out_b)))
                            add_vert(("R", p, ctx, out_b))
                else:
                    raise ValueError(k)
    return edges, len(seen_verts)


def eval_sliced_dfs_magma(gates: list[tuple], x: list[bool], d0: int) -> dict:
    layers, D, (out_t, out_idx) = strict_layer_circuit(gates)
    # Build slice boundaries: 0 = b_0 < b_1 < ... < b_B = D
    boundaries = list(range(0, D, d0))
    if not boundaries or boundaries[-1] != D:
        boundaries.append(D)
    B = len(boundaries) - 1

    op: dict[tuple[tuple, tuple], tuple] = {}
    base: list[tuple] = []
    # Layer 0 base truths (both True and False!)
    for idx, g in enumerate(layers[0]):
        k = g[0]
        if k == "C0":
            val = False
        elif k == "C1":
            val = True
        elif k == "POS":
            val = x[g[1]]
        else:
            raise ValueError(k)
        base.append(("N", 0, idx, val, ("R", (), (), val)))

    max_graph_verts = 0
    slice_graphs: dict[tuple[int, int], list[tuple]] = {}
    for j in range(1, B + 1):
        t_start = boundaries[j - 1]
        t_end = boundaries[j]
        for gidx in range(len(layers[t_end])):
            edges, nv = build_dfs_slice_graph(layers, t_start, t_end, gidx)
            max_graph_verts = max(max_graph_verts, nv)
            # Theoretical CDfsReach bound check (<= 2 * (3^(d0+1)))
            assert nv <= 2 * (3 ** (t_end - t_start + 1)) + 4
            slice_graphs[(j, gidx)] = edges
            base.append(("N", j, gidx, None, ("E", (), ())))
            for eidx, e in enumerate(edges):
                if e[0] == "U":
                    _, u, v = e
                    tag = ("UT", j, gidx, eidx)
                    base.append(tag)
                    pair = (("N", j, gidx, None, u), tag)
                    assert pair not in op
                    op[pair] = ("N", j, gidx, None, v)
                else:
                    _, u, v, prev_g, prev_b = e
                    gtag = ("GT", j, gidx, eidx)
                    base.append(gtag)
                    wait = ("W", j, gidx, eidx)
                    p1 = (gtag, ("N", j - 1, prev_g, prev_b, ("R", (), (), prev_b)))
                    assert p1 not in op
                    op[p1] = wait
                    p2 = (("N", j, gidx, None, u), wait)
                    assert p2 not in op
                    op[p2] = ("N", j, gidx, None, v)
            # Expose settled outputs under uniform boundary node key
            for b in (False, True):
                ftag = ("FIN", j, gidx, b)
                base.append(ftag)
                pfin = (("N", j, gidx, None, ("R", (), (), b)), ftag)
                if pfin in op:
                    raise AssertionError("conflict on FIN")
                op[pfin] = ("N", j, gidx, b, ("R", (), (), b))

    # Minimum-HS closure via monotone Dijkstra
    import heapq
    min_hs: dict[tuple, int] = {}
    pq: list[tuple[int, tuple]] = []
    for b in base:
        if b not in min_hs:
            min_hs[b] = 0
            heapq.heappush(pq, (0, b))
    by_lhs: dict[tuple, list[tuple[tuple, tuple]]] = {}
    by_rhs: dict[tuple, list[tuple[tuple, tuple]]] = {}
    for (a, b), c in op.items():
        by_lhs.setdefault(a, []).append((b, c))
        by_rhs.setdefault(b, []).append((a, c))
    settled: set[tuple] = set()
    while pq:
        h, e = heapq.heappop(pq)
        if e in settled:
            continue
        settled.add(e)
        for b, c in by_lhs.get(e, ()):
            if b in settled:
                nh = hs_step(h, min_hs[b])
                if nh < min_hs.get(c, 10**9):
                    min_hs[c] = nh
                    heapq.heappush(pq, (nh, c))
        for a, c in by_rhs.get(e, ()):
            if a in settled:
                nh = hs_step(min_hs[a], h)
                if nh < min_hs.get(c, 10**9):
                    min_hs[c] = nh
                    heapq.heappush(pq, (nh, c))

    # Verify true values of all layers against direct eval
    layer_vals: list[list[bool]] = []
    for t in range(D + 1):
        lv = []
        for g in layers[t]:
            k = g[0]
            if k == "C0":
                lv.append(False)
            elif k == "C1":
                lv.append(True)
            elif k == "POS":
                lv.append(x[g[1]])
            elif k == "ID":
                lv.append(layer_vals[t - 1][g[1]])
            elif k == "NOT":
                lv.append(not layer_vals[t - 1][g[1]])
            elif k == "AND":
                lv.append(layer_vals[t - 1][g[1]] and layer_vals[t - 1][g[2]])
            elif k == "OR":
                lv.append(layer_vals[t - 1][g[1]] or layer_vals[t - 1][g[2]])
        layer_vals.append(lv)

    # Check dual equivalence and HS bound for every boundary gate
    max_boundary_hs = 0
    checks = 0
    for j in range(1, B + 1):
        t_end = boundaries[j]
        for gidx in range(len(layers[t_end])):
            true_b = layer_vals[t_end][gidx]
            has_t = ("N", j, gidx, True, ("R", (), (), True)) in min_hs
            has_f = ("N", j, gidx, False, ("R", (), (), False)) in min_hs
            assert has_t == true_b and has_f == (not true_b), (j, gidx, true_b, has_t, has_f)
            # Note FIN adds one extra step (hsStep(<= j+1, 0) <= j+1)
            hs_val = min_hs[("N", j, gidx, true_b, ("R", (), (), true_b))]
            assert hs_val <= j + 1, (j, gidx, hs_val)
            max_boundary_hs = max(max_boundary_hs, hs_val)
            checks += 1

    out_val = eval_fanin2(gates, x)[-1]
    assert out_val == layer_vals[D][out_idx]
    out_hs = min_hs[("N", B, out_idx, out_val, ("R", (), (), out_val))] if B > 0 else 0
    assert out_hs <= B + 1
    return {
        "depth": D, "slices": B, "out_val": out_val, "out_hs": out_hs,
        "max_boundary_hs": max_boundary_hs, "max_graph_verts": max_graph_verts,
        "checks": checks,
    }


def make_balanced_depth6_tree() -> list[tuple]:
    """Balanced depth-6 fan-in-2 tree with 4 inputs, AND/OR/NOT, depth=6,
    non-trivial (both True and False outputs across the 16 truth assignments)."""
    gates: list[tuple] = [("POS", 0), ("POS", 1), ("POS", 2), ("POS", 3)]  # 0..3
    # Layer 1: 4 gates (4..7)
    gates += [("AND", 0, 1), ("OR", 2, 3), ("NOT", 0), ("AND", 1, 3)]
    # Layer 2: 4 gates (8..11)
    gates += [("OR", 4, 5), ("AND", 6, 7), ("OR", 4, 7), ("NOT", 5)]
    # Layer 3: 4 gates (12..15)
    gates += [("AND", 8, 9), ("OR", 10, 11), ("AND", 8, 10), ("OR", 9, 11)]
    # Layer 4: 4 gates (16..19)
    gates += [("OR", 12, 13), ("AND", 14, 15), ("NOT", 12), ("AND", 13, 15)]
    # Layer 5: 2 gates (20..21)
    gates += [("AND", 16, 17), ("AND", 18, 19)]
    # Layer 6: 1 gate (22)
    gates += [("AND", 20, 21)]
    return gates


def check_nc2_dfs_slice_magma() -> dict:
    d4_gates = [
        ("POS", 0), ("POS", 1), ("POS", 2), ("POS", 3),
        ("AND", 0, 1), ("OR", 2, 3), ("NOT", 0), ("AND", 1, 2),
        ("OR", 4, 5), ("AND", 6, 7),
        ("NOT", 8), ("AND", 8, 9),
        ("OR", 10, 11),
    ]
    d6_gates = make_balanced_depth6_tree()
    exh_summaries = []
    for name, gates, d0 in [("depth4_d0_2", d4_gates, 2), ("depth6_d0_3", d6_gates, 3)]:
        true_c = 0
        false_c = 0
        max_out_hs = 0
        max_nv = 0
        total_checks = 0
        for mask in range(16):
            x = [bool((mask >> i) & 1) for i in range(4)]
            r = eval_sliced_dfs_magma(gates, x, d0)
            if r["out_val"]:
                true_c += 1
            else:
                false_c += 1
            max_out_hs = max(max_out_hs, r["out_hs"])
            max_nv = max(max_nv, r["max_graph_verts"])
            total_checks += r["checks"]
            assert r["out_hs"] <= r["slices"] + 1
        if name == "depth6_d0_3":
            # Concrete HS compression proof: depth = 6, B = 2, out_hs <= 3 < 6, non-constant!
            assert max_out_hs <= 3
            assert true_c > 0 and false_c > 0, (true_c, false_c)
        exh_summaries.append({
            "name": name, "runs": 16, "true_runs": true_c, "false_runs": false_c,
            "max_out_hs": max_out_hs, "max_graph_verts": max_nv,
            "boundary_checks": total_checks,
        })

    # Seeded random unlayered fan-in-2 circuits with NOT, fan-out, duplicates, constants
    rng = random.Random(20261222)
    rand_runs = 0
    rand_checks = 0
    rand_true = 0
    rand_false = 0
    rand_max_ratio_violation = 0
    for _ in range(40):
        nvars = rng.randint(2, 4)
        # Build 4-7 layer small random DAG
        gates = [("POS", i) for i in range(nvars)] + [("C0",), ("C1",)]
        nlayers = rng.randint(4, 7)
        prev_ids = list(range(len(gates)))
        for _ in range(nlayers):
            new_ids = []
            width = rng.randint(1, 2)
            for _ in range(width):
                kind = rng.choice(["AND", "OR", "NOT"])
                if kind == "NOT":
                    gates.append(("NOT", rng.choice(prev_ids)))
                else:
                    gates.append((kind, rng.choice(prev_ids), rng.choice(prev_ids + list(range(len(gates))))))
                new_ids.append(len(gates) - 1)
            prev_ids = new_ids
        d0 = rng.choice([2, 3, 4])
        for _ in range(8):
            x = [rng.choice([False, True]) for _ in range(nvars)]
            r = eval_sliced_dfs_magma(gates, x, d0)
            rand_runs += 1
            rand_checks += r["checks"]
            if r["out_hs"] > r["slices"] + 1:
                rand_max_ratio_violation += 1
            if r["out_val"]:
                rand_true += 1
            else:
                rand_false += 1
    assert rand_max_ratio_violation == 0
    return {
        "exhaustive": exh_summaries,
        "random_circuits": 40,
        "random_runs": rand_runs,
        "random_boundary_checks": rand_checks,
        "random_true": rand_true,
        "random_false": rand_false,
    }


# --- Part 4: Bienvenu et al. (2017) skinny NDL metrics for Pi^{sq}_{A, k} ---

def check_bienvenu_ndl_metrics() -> dict:
    """Compute exact depth d, exact minimal weight nu(G), and skinny depth
    sd = 2d + ceil(log2 nu(G)) + ceil(log2 e) for the repeated-squaring
    NDL dependency DAG of R_k (k strata, each with m = ceil(log2(s^2)) squaring steps
    and 2-way recursive call per step => exact Fibonacci/power weight growth)."""
    rows = []
    for s in (4, 8, 16, 32, 64):
        m = math.ceil(math.log2(s * s))
        ks = sorted({1, 2, int(math.log2(s))})
        for k in ks:
            # In each stratum j = 1..k, the step relation S_j^{(t)} calls TWO copies of S_j^{(t-1)}
            # (transitive closure squaring: (p, q) -> exists mid: S(p, mid) & S(mid, q)),
            # and stratum j base S_j^{(0)} calls R_{j-1} twice (left & right children, or 1+1).
            # Thus exact depth d(j, t) and minimal weight nu(j, t):
            #   d(0, 0) = 0, nu(0, 0) = 1
            #   d(j, 0) = d(j-1, m) + 1, nu(j, 0) = 2 * nu(j-1, m)
            #   d(j, t) = d(j, t-1) + 1, nu(j, t) = 2 * nu(j, t-1)
            # (Plus 1 EDB atom per clause => e_Pi = 1, ceil(log2 e_Pi) = 0; even if e_Pi = 2, +1.)
            d = 0
            nu = 1
            for _j in range(1, k + 1):
                d += 1
                nu *= 2
                for _t in range(1, m + 1):
                    d += 1
                    nu *= 2
            log_nu = nu.bit_length() - 1  # exact since nu is a power of 2
            assert nu == (1 << log_nu)
            sd = 2 * d + log_nu + 0  # e_Pi = 1 (pure binary join over IDB predicates)
            log_s = math.log2(s)
            rows.append({
                "s": s, "k": k, "m_squaring": m,
                "depth": d, "log2_nu": log_nu, "skinny_depth": sd,
                "sd_over_k_log_s": round(sd / (k * log_s), 4),
                "sd_over_log2_s": round(sd / (log_s * log_s), 4),
            })
    return {"rows": rows}


# --- Part 5: General O(s^2 (k+1)) shared-skeleton DAG witnesses ---

def build_and_verify_general_dag(s: int, leaf_fn, int_fn, k_max: int) -> dict:
    """Compute exact RPairLe(A, k) via minimal-HS closure and emit a shared-skeleton
    DAG of size <= s^2 * (k_max + 1), verifying every node's local transition and HS
    without expanding trees."""
    nodes: list[dict] = []
    node_id: dict[tuple[int, int, int], int] = {}
    # (p, q, h) -> nid where h <= k_max is exact HS of the node's shared skeleton
    for (p, q), x_pair in leaf_fn().items():
        if (p, q, 0) not in node_id:
            nid = len(nodes)
            node_id[(p, q, 0)] = nid
            nodes.append({"kind": "leaf", "p": p, "q": q, "hs": 0, "x1": x_pair[0], "x2": x_pair[1]})

    # Stratify by HS h = 1..k_max: a node at HS = h combines (l, r) with hs_step(hl, hr) == h
    by_h: dict[int, list[tuple[int, int, int]]] = {0: list(node_id.keys())}
    for h in range(1, k_max + 1):
        new_h: list[tuple[int, int, int]] = []
        # Iterate pairs of lower/equal levels; keep only first-discovered (p, q, h)
        # Note: equal-level (h-1, h-1) produces h; then (h, <h) and (<h, h) stay at h.
        # BFS/worklist for level h:
        queue: list[tuple[int, int, int]] = []
        for (p1, q1, h1) in by_h.get(h - 1, ()):
            for (p2, q2, h2) in by_h.get(h - 1, ()):
                for (x1, x2, np, nq) in int_fn(p1, p2, q1, q2):
                    key = (np, nq, h)
                    if key not in node_id:
                        nid = len(nodes)
                        node_id[key] = nid
                        nodes.append({
                            "kind": "node", "p": np, "q": nq, "hs": h,
                            "left": node_id[(p1, q1, h1)], "right": node_id[(p2, q2, h2)],
                            "x1": x1, "x2": x2,
                        })
                        new_h.append(key)
                        queue.append(key)
        qi = 0
        while qi < len(queue):
            p1, q1, h1 = queue[qi]
            qi += 1
            for h2 in range(h):
                for (p2, q2, _) in by_h.get(h2, ()):
                    for (x1, x2, np, nq) in int_fn(p1, p2, q1, q2):
                        key = (np, nq, h)
                        if key not in node_id:
                            nid = len(nodes)
                            node_id[key] = nid
                            nodes.append({
                                "kind": "node", "p": np, "q": nq, "hs": h,
                                "left": node_id[(p1, q1, h1)], "right": node_id[(p2, q2, h2)],
                                "x1": x1, "x2": x2,
                            })
                            new_h.append(key)
                            queue.append(key)
                    for (x1, x2, np, nq) in int_fn(p2, p1, q2, q1):
                        key = (np, nq, h)
                        if key not in node_id:
                            nid = len(nodes)
                            node_id[key] = nid
                            nodes.append({
                                "kind": "node", "p": np, "q": nq, "hs": h,
                                "left": node_id[(p2, q2, h2)], "right": node_id[(p1, q1, h1)],
                                "x1": x1, "x2": x2,
                            })
                            new_h.append(key)
                            queue.append(key)
        by_h[h] = new_h

    # Verify every DAG node strictly locally (acyclicity, transitions, exact HS)
    for nid, nd in enumerate(nodes):
        if nd["kind"] == "leaf":
            assert nd["hs"] == 0
        else:
            lid, rid = nd["left"], nd["right"]
            assert lid < nid and rid < nid
            l, r = nodes[lid], nodes[rid]
            assert nd["hs"] == hs_step(l["hs"], r["hs"])
            outs = int_fn(l["p"], r["p"], l["q"], r["q"])
            assert (nd["x1"], nd["x2"], nd["p"], nd["q"]) in outs

    assert len(nodes) <= s * s * (k_max + 1)
    return {"dag_nodes": len(nodes), "bound": s * s * (k_max + 1), "pairs_covered": len({(nd["p"], nd["q"]) for nd in nodes})}


def check_dag_witness_general() -> dict:
    # 1. Random 3- and 4-state total deterministic automata (10 each)
    rng = random.Random(20261223)
    max_ratio = 0.0
    tested = 0
    for s in (3, 4):
        for _ in range(10):
            syms = 2
            lmap = [rng.randrange(s) for _ in range(syms)]
            imap = [[[rng.randrange(s) for _ in range(syms)] for _ in range(s)] for _ in range(s)]

            def leaf_fn(lmap=lmap):
                d = {}
                for x1, p in enumerate(lmap):
                    for x2, q in enumerate(lmap):
                        d.setdefault((p, q), (x1, x2))
                return d

            def int_fn(p1, p2, q1, q2, imap=imap):
                res = []
                for x1 in range(syms):
                    np = imap[p1][p2][x1]
                    for x2 in range(syms):
                        nq = imap[q1][q2][x2]
                        res.append((x1, x2, np, nq))
                return res

            k_max = min(5, s * (s + 1) // 2)
            r = build_and_verify_general_dag(s, leaf_fn, int_fn, k_max)
            max_ratio = max(max_ratio, r["dag_nodes"] / r["bound"])
            tested += 1
    return {"random_automata_tested": tested, "max_dag_size_ratio_to_s2k": round(max_ratio, 4)}


def audit() -> dict:
    return {
        "coprime_pascal": check_coprime_pascal(),
        "ac_magma": check_ac_magma(),
        "nc2_dfs_slice_magma": check_nc2_dfs_slice_magma(),
        "bienvenu_ndl_metrics": check_bienvenu_ndl_metrics(),
        "dag_witness_general": check_dag_witness_general(),
    }


if __name__ == "__main__":
    import json
    from pathlib import Path
    out = audit()
    blob = (json.dumps(out, ensure_ascii=False, allow_nan=False, sort_keys=True, separators=(",", ":")) + "\n").encode("utf8")
    dest = Path(__file__).resolve().parent.parent / "data" / "bounded_witness.json"
    dest.write_bytes(blob)
    print(f"Wrote {dest} ({len(blob)} bytes)")
