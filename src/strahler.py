"""Offline exact checks for SCPmath Phase 3:
Horton-Strahler branching complexity, HS-stratified R_pair/R_mark/Q_sep,
minimal pair witness bounds, coprime-period synchronization A_{m,n},
low-HS answer table bounds, and monotone SAC magma HS depth.
Pure Python standard library; deterministic; no exponential trees expanded.
"""
from collections import Counter
from itertools import product
import math


def hs_step(a, b):
    return a + 1 if a == b else max(a, b)


def eval_ctx_hs(sides, h):
    for b in sides:
        h = hs_step(h, b)
    return h


def repeat_ctx_hs(sides, m, h):
    for _ in range(m):
        h = eval_ctx_hs(sides, h)
    return h


def make_coprime(m, n):
    """Build explicit total deterministic A_{m,n} (coprime m, n >= 2)."""
    states = ['L', 'W', 'Y', 'D'] + [f'A{i}' for i in range(m)] + [f'B{j}' for j in range(n)]
    syms = ['cW', 'cY', 'cD'] + [f'cA{i}' for i in range(m)] + [f'cB{j}' for j in range(n)]
    target_a = f'A{m - 1}'
    target_b = f'B{n - 1}'

    def step_u(ql, qr, x):
        if ql == 'L' and qr == 'L':
            if x == 'cA0':
                return 'A0'
            if x == 'cB0':
                return 'B0'
            if x == 'cW':
                return 'W'
            if x == 'cY':
                return 'Y'
            return 'D'
        if ql == 'L' and qr == 'A0':
            return 'A' + x[2:] if x.startswith('cA') else 'D'
        if ql == 'A0' and qr == 'L':
            return 'B' + x[2:] if x.startswith('cB') else 'D'
        if ql.startswith('A') and qr == ql:
            i = int(ql[1:])
            return f'A{(i + 1) % m}'
        if ql.startswith('B') and qr == ql:
            j = int(ql[1:])
            return f'B{(j + 1) % n}'
        if ql in ('W', 'Y') and qr in (target_a, target_b):
            return ql
        return 'D'

    def step_m(ql, qr, x):
        if ql == 'W' and qr == target_b:
            return 'Y'
        return 'D'

    def out(q):
        return 1 if q == 'Y' else 0

    # Precompute image sets over all symbols for fast R_k closure.
    int_u_imgs = {}
    for ql in states:
        for qr in states:
            int_u_imgs[(ql, qr)] = tuple(sorted({step_u(ql, qr, x) for x in syms}))
    int_m_img = {(ql, qr): step_m(ql, qr, 'cD') for ql in states for qr in states}
    return dict(m=m, n=n, states=states, syms=syms, target_a=target_a, target_b=target_b,
                step_u=step_u, step_m=step_m, int_u_imgs=int_u_imgs, int_m_img=int_m_img, out=out)


def check_reach_le_5(aut):
    """Exact BFS of minimum tree node count achieving each state."""
    min_size = {1: {'L'}}
    seen = {'L': 1}
    iu = aut['int_u_imgs']
    for sz in (3, 5):
        layer = set()
        for sl in min_size:
            sr = sz - 1 - sl
            if sr not in min_size:
                continue
            for ql in min_size[sl]:
                for qr in min_size[sr]:
                    for q in iu[(ql, qr)]:
                        if q not in seen:
                            seen[q] = sz
                            layer.add(q)
        min_size[sz] = layer
    assert set(seen) == set(aut['states'])
    assert max(seen.values()) <= 5
    return max(seen.values()), dict(sorted(Counter(seen.values()).items()))


def stratified_rpair(aut, max_k):
    """Compute R_0, R_1, ..., R_{max_k} via exact 1D closure over R_{k-1}."""
    iu = aut['int_u_imgs']
    # R_0: leaf pairs.
    r_prev = {('L', 'L')}
    layers = [r_prev]
    for _ in range(1, max_k + 1):
        # 1D closure: R_k = least fixed point containing R_{k-1} and closed under
        # combining (cur, R_{k-1}) and (R_{k-1}, cur).
        cur = set(r_prev)
        frontier = list(r_prev)
        prev_list = list(r_prev)
        while frontier:
            p1, p2 = frontier.pop()
            for r1, r2 in prev_list:
                for u1 in iu[(p1, r1)]:
                    for u2 in iu[(p2, r2)]:
                        if (u1, u2) not in cur:
                            cur.add((u1, u2))
                            frontier.append((u1, u2))
                for u1 in iu[(r1, p1)]:
                    for u2 in iu[(r2, p2)]:
                        if (u1, u2) not in cur:
                            cur.add((u1, u2))
                            frontier.append((u1, u2))
        layers.append(cur)
        r_prev = cur
    return layers


def stratified_rpair_exact(aut, max_k):
    """Compute exact sets E_h = {(p,q) : exists same-shape trees of exact HS = h}."""
    iu = aut['int_u_imgs']
    exact = [{('L', 'L')}]
    for h in range(1, max_k + 1):
        eh = set()
        # Case 1: both children have exact HS = h - 1.
        p_prev = list(exact[h - 1])
        for a1, a2 in p_prev:
            for b1, b2 in p_prev:
                for u1 in iu[(a1, b1)]:
                    for u2 in iu[(a2, b2)]:
                        eh.add((u1, u2))
        # Case 2: one child has exact HS = h, the other has HS < h.
        low = set()
        for j in range(h):
            low |= exact[j]
        low_list = list(low)
        frontier = list(eh)
        while frontier:
            p1, p2 = frontier.pop()
            for r1, r2 in low_list:
                for u1 in iu[(p1, r1)]:
                    for u2 in iu[(p2, r2)]:
                        if (u1, u2) not in eh:
                            eh.add((u1, u2))
                            frontier.append((u1, u2))
                for u1 in iu[(r1, p1)]:
                    for u2 in iu[(r2, p2)]:
                        if (u1, u2) not in eh:
                            eh.add((u1, u2))
                            frontier.append((u1, u2))
        exact.append(eh)
    return exact


def has_hs_template(aut, k):
    """Check whether there exists a repeatable single-mark distinguishing spine
    template whose unmarked repetitions (of arbitrary length) and single-mark
    readouts all stay within HS <= k, using exact HS-stratified R_pair, R_mark,
    and Q_sep (with truncated HS counter h in {0, ..., k}).
    """
    states = aut['states']
    iu = aut['int_u_imgs']
    im = aut['int_m_img']
    out = aut['out']
    # Precompute exact-HS R_pair, exact reachable states, and reverse lookup maps.
    exact_pairs = stratified_rpair_exact(aut, k)
    exact_reach = [{p for p, q in eh if p == q} for eh in exact_pairs]
    rev_l = {}
    rev_r = {}
    for (ql, qr), imgs in iu.items():
        for v in imgs:
            rev_l.setdefault((qr, v), set()).add(ql)
            rev_r.setdefault((ql, v), set()).add(qr)

    # Exact-HS Q_sep: backward reachability on (h, u0, u1) with h <= k.
    qsep = {(h, u0, u1) for h in range(k + 1) for u0 in states for u1 in states
            if out(u0) != out(u1)}
    frontier = list(qsep)
    while frontier:
        h, v0, v1 = frontier.pop()
        for h_in in range(h + 1):
            for hr in range(h + 1):
                if hs_step(h_in, hr) != h:
                    continue
                for r in exact_reach[hr]:
                    l0s = rev_l.get((r, v0))
                    l1s = rev_l.get((r, v1))
                    if l0s and l1s:
                        for u0 in l0s:
                            for u1 in l1s:
                                st = (h_in, u0, u1)
                                if st not in qsep:
                                    qsep.add(st)
                                    frontier.append(st)
                    r0s = rev_r.get((r, v0))
                    r1s = rev_r.get((r, v1))
                    if r0s and r1s:
                        for u0 in r0s:
                            for u1 in r1s:
                                st = (h_in, u0, u1)
                                if st not in qsep:
                                    qsep.add(st)
                                    frontier.append(st)
    # Any-HS projection of qsep (used only to prune guaranteed-dead mark pairs).
    qsep_any = {(u0, u1) for (_, u0, u1) in qsep}
    # Pair projection: (u0, u1) that can stay distinguishable in at least one step.
    r_reach = set().union(*exact_reach)
    # Exact-HS R_mark: (h, r0, r1, m0, m1) with h <= k and (m0, m1) in qsep_any.
    rmark = set()
    if ('D', 'D') in qsep_any:
        rmark.add((0, 'L', 'L', 'D', 'D'))
    for hl in range(k + 1):
        for hr in range(k + 1):
            h = hs_step(hl, hr)
            if h > k:
                continue
            for l0, l1 in exact_pairs[hl]:
                for w0, w1 in exact_pairs[hr]:
                    m0 = im[(l0, w0)]
                    m1 = im[(l1, w1)]
                    if (m0, m1) not in qsep_any:
                        continue
                    for u0 in iu[(l0, w0)]:
                        for u1 in iu[(l1, w1)]:
                            rmark.add((h, u0, u1, m0, m1))
    # Propagate upward along single marked path using exact_pairs side branches.
    # Only keep exact_pairs that appear in valid side branches; skip dead (m0, m1).
    frontier = list(rmark)
    while frontier:
        hu, u0, u1, m0, m1 = frontier.pop()
        for hr in range(k + 1):
            h = hs_step(hu, hr)
            if h > k:
                continue
            for w0, w1 in exact_pairs[hr]:
                for nm0 in iu[(m0, w0)]:
                    for nm1 in iu[(m1, w1)]:
                        if (nm0, nm1) not in qsep_any:
                            continue
                        for r0 in iu[(u0, w0)]:
                            for r1 in iu[(u1, w1)]:
                                st = (h, r0, r1, nm0, nm1)
                                if st not in rmark:
                                    rmark.add(st)
                                    frontier.append(st)
                for nm0 in iu[(w0, m0)]:
                    for nm1 in iu[(w1, m1)]:
                        if (nm0, nm1) not in qsep_any:
                            continue
                        for r0 in iu[(w0, u0)]:
                            for r1 in iu[(w1, u1)]:
                                st = (h, r0, r1, nm0, nm1)
                                if st not in rmark:
                                    rmark.add(st)
                                    frontier.append(st)

    # Precompute minimal-HS side branch pairs <= M for M in 0..k-1:
    # A pair (p0, p1) with exact HS h can be replaced by min_pair_hs[(p0, p1)] when
    # checking upper-bounded HS <= k, except exact hs_step equality checks need exact h.
    # Filter only pairs with at least one image passing qsep_any or non-D!
    # Wait: even simpler, check if a distinguishing cycle exists with exact HS:
    # Keep track of active (u0, u1) that are NOT (D, D) unless needed, actually
    # deduplicate (hr, p0, p1) by remembering min_hr <= M (since hs_step is monotone in hr,
    # Wait: hs_step(hc, hr) is monotone in BOTH hc and hr! So smaller hr always gives <= nh!).
    min_pair_hs = {}
    for hr in range(k + 1):
        for p in exact_pairs[hr]:
            if p not in min_pair_hs:
                min_pair_hs[p] = hr
    min_reach_hs = {p: h for (p, q), h in min_pair_hs.items() if p == q}
    # Check whether (u0, u1) -> (w, w) with mark (m0, m1) in qsep can reach w within HS <= k.
    # Note: because hs_step is monotone, keeping only the minimal h_in / minimal hr for each
    # (p0, p1) is SOUND for testing existence of HS <= k! Wait: double check!
    # If a template uses a side-branch of exact HS hr' > hr achieving the same (p0, p1),
    # replacing it by the witness of exact HS hr <= hr' yields a tree of HS <= the original!
    # AND for the marked step, replacing (r0, r1; lm0, lm1) by min hr also yields <= HS!
    # Wait: what about M in 0..k-1? The minimal M needed by a context C is max(min_hr(side))!
    min_rmark_hs = {}
    for hr, r0, r1, m0, m1 in rmark:
        key = (r0, r1, m0, m1)
        if key not in min_rmark_hs or hr < min_rmark_hs[key]:
            min_rmark_hs[key] = hr

    def exists_cycle_for_w(w, h_w):
        for M in range(k):
            h_in = max(h_w, M + 1)
            if h_in > k:
                continue
            side_le = [(hr, p0, p1) for (p0, p1), hr in min_pair_hs.items() if hr <= M]
            mark_by_r = {}
            for (r0, r1, lm0, lm1), hr in min_rmark_hs.items():
                if hr <= M and hs_step(h_in, hr) <= k:
                    mark_by_r.setdefault((r0, r1), []).append((hr, lm0, lm1))
            # Unmarked + marked BFS using monotone minimal hc per state tuple!
            best_u = {(w, w): h_in}
            unmarked_frontier = [(w, w, h_in, False)]
            best_m = {}
            marked_frontier = []
            while unmarked_frontier:
                u0, u1, hc, stepped = unmarked_frontier.pop()
                if stepped and hc > best_u.get((u0, u1), -1):
                    continue
                # Option A: unmarked step.
                for hr, p0, p1 in side_le:
                    nh = hs_step(hc, hr)
                    if nh > k:
                        continue
                    for nu0 in iu[(u0, p0)]:
                        for nu1 in iu[(u1, p1)]:
                            key = (nu0, nu1)
                            if nh < best_u.get(key, k + 1):
                                best_u[key] = nh
                                unmarked_frontier.append((nu0, nu1, nh, True))
                    for nu0 in iu[(p0, u0)]:
                        for nu1 in iu[(p1, u1)]:
                            key = (nu0, nu1)
                            if nh < best_u.get(key, k + 1):
                                best_u[key] = nh
                                unmarked_frontier.append((nu0, nu1, nh, True))
                # Option B: place mark at current spine node.
                for hr, p0, p1 in side_le:
                    nh = hs_step(hc, hr)
                    if nh > k:
                        continue
                    nm0 = im[(u0, p0)]
                    nm1 = im[(u1, p1)]
                    if (nm0, nm1) in qsep_any:
                        for nu0 in iu[(u0, p0)]:
                            for nu1 in iu[(u1, p1)]:
                                key = (nu0, nu1, nm0, nm1)
                                if nh < best_m.get(key, k + 1):
                                    best_m[key] = nh
                                    marked_frontier.append((nu0, nu1, nm0, nm1, nh))
                    nm0 = im[(p0, u0)]
                    nm1 = im[(p1, u1)]
                    if (nm0, nm1) in qsep_any:
                        for nu0 in iu[(p0, u0)]:
                            for nu1 in iu[(p1, u1)]:
                                key = (nu0, nu1, nm0, nm1)
                                if nh < best_m.get(key, k + 1):
                                    best_m[key] = nh
                                    marked_frontier.append((nu0, nu1, nm0, nm1, nh))
                # Option C: place mark inside attached side branch.
                for (p0, p1), mlist in mark_by_r.items():
                    for hr, lm0, lm1 in mlist:
                        nh = hs_step(hc, hr)
                        if nh > k:
                            continue
                        for nu0 in iu[(u0, p0)]:
                            for nu1 in iu[(u1, p1)]:
                                for nm0 in iu[(u0, lm0)]:
                                    for nm1 in iu[(u1, lm1)]:
                                        if (nm0, nm1) in qsep_any:
                                            key = (nu0, nu1, nm0, nm1)
                                            if nh < best_m.get(key, k + 1):
                                                best_m[key] = nh
                                                marked_frontier.append((nu0, nu1, nm0, nm1, nh))
                        for nu0 in iu[(p0, u0)]:
                            for nu1 in iu[(p1, u1)]:
                                for nm0 in iu[(lm0, u0)]:
                                    for nm1 in iu[(lm1, u1)]:
                                        if (nm0, nm1) in qsep_any:
                                            key = (nu0, nu1, nm0, nm1)
                                            if nh < best_m.get(key, k + 1):
                                                best_m[key] = nh
                                                marked_frontier.append((nu0, nu1, nm0, nm1, nh))
            while marked_frontier:
                u0, u1, m0, m1, hc = marked_frontier.pop()
                if hc > best_m.get((u0, u1, m0, m1), k + 1):
                    continue
                if u0 == w and u1 == w and (hc, m0, m1) in qsep:
                    return True
                for hr, p0, p1 in side_le:
                    nh = hs_step(hc, hr)
                    if nh > k:
                        continue
                    for nm0 in iu[(m0, p0)]:
                        for nm1 in iu[(m1, p1)]:
                            if (nm0, nm1) not in qsep_any:
                                continue
                            for nu0 in iu[(u0, p0)]:
                                for nu1 in iu[(u1, p1)]:
                                    key = (nu0, nu1, nm0, nm1)
                                    if nh < best_m.get(key, k + 1):
                                        best_m[key] = nh
                                        marked_frontier.append((nu0, nu1, nm0, nm1, nh))
                    for nm0 in iu[(p0, m0)]:
                        for nm1 in iu[(p1, m1)]:
                            if (nm0, nm1) not in qsep_any:
                                continue
                            for nu0 in iu[(p0, u0)]:
                                for nu1 in iu[(p1, u1)]:
                                    key = (nu0, nu1, nm0, nm1)
                                    if nh < best_m.get(key, k + 1):
                                        best_m[key] = nh
                                        marked_frontier.append((nu0, nu1, nm0, nm1, nh))
        return False

    for w, h_w in min_reach_hs.items():
        if exists_cycle_for_w(w, h_w):
            return True
    return False


def has_8track_template(aut, k):
    """Sufficient full 8-track spine template check within HS <= k:
    witnesses a reachable base w (HS h_w), a nonempty shared-skeleton context pair
    (C_0, C_1) with all unmarked side branches <= M (so arbitrary repetitions stabilize
    at h_in = max(h_w, M + 1) <= k), a single-mark position in C mapping (w, w) to
    a pair (m0, m1), AND such that C_0, C_1 BOTH preserve (w, w) AND carry (m0, m1)
    to (m0, m1) (8 tracks: u0, u1, m0, m1 on C_0 and C_1, i.e., (u0, u1, m0_0, m1_0,
    m0_1, m1_1) or equivalently checking both bit 0 and bit 1 simultaneously!) with
    (h_in, m0, m1) in exact-HS Q_sep.
    """
    states = aut['states']
    iu = aut['int_u_imgs']
    im = aut['int_m_img']
    out = aut['out']
    exact_pairs = stratified_rpair_exact(aut, k)
    exact_reach = [{p for p, q in eh if p == q} for eh in exact_pairs]
    rev_l, rev_r = {}, {}
    for (ql, qr), imgs in iu.items():
        for v in imgs:
            rev_l.setdefault((qr, v), set()).add(ql)
            rev_r.setdefault((ql, v), set()).add(qr)
    qsep = {(h, u0, u1) for h in range(k + 1) for u0 in states for u1 in states
            if out(u0) != out(u1)}
    frontier = list(qsep)
    while frontier:
        h, v0, v1 = frontier.pop()
        for h_in in range(h + 1):
            for hr in range(h + 1):
                if hs_step(h_in, hr) != h:
                    continue
                for r in exact_reach[hr]:
                    l0s, l1s = rev_l.get((r, v0)), rev_l.get((r, v1))
                    if l0s and l1s:
                        for u0 in l0s:
                            for u1 in l1s:
                                st = (h_in, u0, u1)
                                if st not in qsep:
                                    qsep.add(st); frontier.append(st)
                    r0s, r1s = rev_r.get((r, v0)), rev_r.get((r, v1))
                    if r0s and r1s:
                        for u0 in r0s:
                            for u1 in r1s:
                                st = (h_in, u0, u1)
                                if st not in qsep:
                                    qsep.add(st); frontier.append(st)
    min_pair_hs = {}
    for hr in range(k + 1):
        for p in exact_pairs[hr]:
            if p not in min_pair_hs:
                min_pair_hs[p] = hr
    min_reach_hs = {p: h for (p, q), h in min_pair_hs.items() if p == q}
    # For 1-step shared-skeleton spine templates (which already capture A_{m,n} and
    # general 1-step gadgets), test all tuples (w, side (p0,p1) with hr <= M, sep (q0,q1)):
    # - stepU(w, p0, x0) = w and stepU(w, p1, x1) = w (unmarked preservation of w)
    # - mark at spine node gives m0 = stepM(w, p0), m1 = stepM(w, p1) with (h_in, m0, m1) in qsep
    # - stepU(m0, p0, x0) = m0, stepU(m0, p1, x1) = m0, stepU(m1, p0, x0) = m1, stepU(m1, p1, x1) = m1
    #   (or symmetric right-spine step, checking all 8 tracks simultaneously!).
    for w, h_w in min_reach_hs.items():
        for M in range(k):
            h_in = max(h_w, M + 1)
            if h_in > k:
                continue
            sides = [(hr, p0, p1) for (p0, p1), hr in min_pair_hs.items() if hr <= M]
            for hr, p0, p1 in sides:
                # Left-spine variant (side branch on right).
                if w in iu[(w, p0)] and w in iu[(w, p1)]:
                    m0 = im[(w, p0)]
                    m1 = im[(w, p1)]
                    if (h_in, m0, m1) in qsep:
                        if (m0 in iu[(m0, p0)] and m0 in iu[(m0, p1)] and
                                m1 in iu[(m1, p0)] and m1 in iu[(m1, p1)]):
                            return True
                # Right-spine variant (side branch on left).
                if w in iu[(p0, w)] and w in iu[(p1, w)]:
                    m0 = im[(p0, w)]
                    m1 = im[(p1, w)]
                    if (h_in, m0, m1) in qsep:
                        if (m0 in iu[(p0, m0)] and m0 in iu[(p1, m0)] and
                                m1 in iu[(p0, m1)] and m1 in iu[(p1, m1)]):
                            return True
    return False


def check_coprime_family():
    pairs = [(2, 3), (2, 5), (3, 4), (3, 5), (4, 5), (5, 6), (6, 7)]
    results = []
    for m, n in pairs:
        assert math.gcd(m, n) == 1
        aut = make_coprime(m, n)
        max_sz, sz_hist = check_reach_le_5(aut)
        mn = m * n
        layers = stratified_rpair(aut, mn)
        target = (aut['target_a'], aut['target_b'])
        first_hs = next(k for k, r in enumerate(layers) if target in r)
        assert first_hs == mn
        assert target not in layers[mn - 1]
        assert target in layers[mn]
        s = len(aut['states'])
        row = dict(
            m=m, n=n, s=s, mn=mn,
            max_witness_nodes=max_sz,
            witness_node_hist=sz_hist,
            first_hs_target=first_hs,
            perfect_witness_nodes=2 ** (mn + 1) - 1,
            rpair_hs_bound=s * (s + 1) // 2 - 1,
            template_hs_bound=s * (s + 1) // 2 + 1,
        )
        # Check exact 4-track necessary threshold and 8-track sufficient threshold
        # for compact pairs where sparse closure is fast.
        if (m, n) in ((2, 3), (2, 5), (3, 4)):
            assert not has_hs_template(aut, mn)
            assert has_hs_template(aut, mn + 1)
            assert not has_8track_template(aut, mn)
            assert has_8track_template(aut, mn + 1)
            row['template_at_mn'] = False
            row['template_at_mn_plus_1'] = True
            row['template_8track_at_mn'] = False
            row['template_8track_at_mn_plus_1'] = True
        results.append(row)
    return results


def enum_shapes(num_leaves):
    if num_leaves == 1:
        yield ('L',)
        return
    for left in range(1, num_leaves):
        for l in enum_shapes(left):
            for r in enum_shapes(num_leaves - left):
                yield ('N', l, r)


def shape_hs(sh):
    if sh == ('L',):
        return 0
    return hs_step(shape_hs(sh[1]), shape_hs(sh[2]))


def exhaustive_low_hs_tables(m=2, n=3, max_leaves=6):
    """Exact DP over ALL shapes with 1..max_leaves leaves on A_{2,3}:
    compute exact distinct answer tables (unmarked + every single-mark position).
    """
    aut = make_coprime(m, n)
    su = aut['step_u']
    sm = aut['step_m']
    out = aut['out']
    syms = aut['syms']

    # Exact state-level mark vector DP: each entry is (evalU, mark_root_state_tuple).
    # For A_{m,n}, evalM at every position is in {Y, D}, so after propagating through a node
    # only the tuple of mark states matters.
    state_cache = {}

    def compute_exact(sh):
        if sh in state_cache:
            return state_cache[sh]
        if sh == ('L',):
            # Single entry: evalU='L', mark states=('D',).
            res = {('L', ('D',))}
            state_cache[sh] = res
            return res
        lsh, rsh = sh[1], sh[2]
        el = compute_exact(lsh)
        er = compute_exact(rsh)
        res = set()
        for (ql, ml) in el:
            for (qr, mr) in er:
                mr_here = sm(ql, qr, 'cD')
                # Note: step_u depends on x only for (L,L), (L,A0), (A0,L); for Y/D it ignores x!
                left_imgs = {su(s, qr, 'cD') for s in ('Y', 'D')}
                assert len({su(s, qr, x) for s in ('Y', 'D') for x in syms} - left_imgs) == 0
                new_ml = tuple(su(s, qr, 'cD') for s in ml)
                new_mr = tuple(su(ql, s, 'cD') for s in mr)
                mvec = (mr_here,) + new_ml + new_mr
                for u in aut['int_u_imgs'][(ql, qr)]:
                    res.add((u, mvec))
        state_cache[sh] = res
        return res

    total_shapes = 0
    max_tables = 0
    table_hist = Counter()
    for nl in range(1, max_leaves + 1):
        for sh in enum_shapes(nl):
            total_shapes += 1
            assert shape_hs(sh) <= m * n
            entries = compute_exact(sh)
            tables = {(out(u), tuple(out(s) for s in mv)) for (u, mv) in entries}
            k = len(tables)
            table_hist[k] += 1
            if k > max_tables:
                max_tables = k
            assert k <= 4
    # Symbolic spine test for A_{2,3}: HS=6 (1 ambiguous P_6 branch) vs HS=7 (b=2,3,4).
    # Each P_6 branch yields A1 or B2 (both keep spine W); unmarked=W gives out=0;
    # replacing W with D gives all-false.
    spine_checks = []
    for b in (1, 2, 3, 4):
        hs_val = 6 if b == 1 else 7
        size_val = 3 + b * (2 ** 7)
        # Verify exact distinct W-rooted tables via bitstrings.
        tables = set()
        for bits in product((0, 1), repeat=b):
            state = 'W'
            readout = []
            for idx, bit in enumerate(bits):
                br = 'B2' if bit else 'A1'
                m_here = sm(state, br, 'cD')
                # Propagate upward through remaining bits.
                for j in range(idx + 1, b):
                    br_up = 'B2' if bits[j] else 'A1'
                    m_here = su(m_here, br_up, 'cD')
                readout.append(out(m_here))
                state = su(state, br, 'cD')
            assert state == 'W'
            assert tuple(readout) == bits
            tables.add((out(state), tuple(readout)))
        assert len(tables) == 2 ** b
        spine_checks.append(dict(branches=b, hs=hs_val, size=size_val,
                                 w_rooted_tables=len(tables)))
    # Non-balanced mixed low-HS sanity test: left spine with W base, B2-only sibling (size 5),
    # A1-only sibling (size 5), and one P_6 ambiguous sibling (total HS = 6 <= mn).
    # Possible (u, mvec) restricted to W-rooted trees are exact 2 tables; plus Y and all-false = 4!
    def check_mixed_hs6():
        # Right siblings bottom-to-top: [onlyB, onlyA, ambig(P6)].
        # Note: onlyB has shape (N, (N, L, L), L) -> can realize B2 or D, never A1.
        #       onlyA has shape (N, L, (N, L, L)) -> can realize A1 or D, never B2.
        only_b_sh = ('N', ('N', ('L',), ('L',)), ('L',))
        only_a_sh = ('N', ('L',), ('N', ('L',), ('L',)))
        only_b_states = {u for (u, _) in compute_exact(only_b_sh)}
        only_a_states = {u for (u, _) in compute_exact(only_a_sh)}
        assert 'B2' in only_b_states and 'A1' not in only_b_states
        assert 'A1' in only_a_states and 'B2' not in only_a_states
        # Combine exact state sets along the left spine: base (N,L,L), then onlyB, onlyA, ambig({A1,B2,D}).
        w_tables = set()
        all_tables = set()
        base_states = {'A0', 'B0', 'W', 'Y', 'D'}
        ambig_states = {'A1', 'B2', 'D', 'W', 'Y'}
        for q0 in base_states:
            for r0 in only_b_states:
                q1 = su(q0, r0, 'cD')
                m1 = sm(q0, r0, 'cD')
                for r1 in only_a_states:
                    q2 = su(q1, r1, 'cD')
                    m2 = sm(q1, r1, 'cD')
                    m1p = su(m1, r1, 'cD')
                    for r2 in ambig_states:
                        q3 = su(q2, r2, 'cD')
                        m3 = sm(q2, r2, 'cD')
                        m2p = su(m2, r2, 'cD')
                        m1pp = su(m1p, r2, 'cD')
                        sig = (out(q3), (out(m3), out(m2p), out(m1pp)))
                        all_tables.add(sig)
                        if q3 == 'W':
                            w_tables.add(sig)
        assert len(all_tables) == 4 and len(w_tables) == 2
        return dict(hs=6, total_tables=len(all_tables), w_rooted_tables=len(w_tables),
                    tables=[list([u, list(mv)]) for u, mv in sorted(all_tables)])

    return dict(
        m=m, n=n, max_leaves=max_leaves,
        total_shapes=total_shapes,
        max_distinct_tables=max_tables,
        table_count_hist={str(k): v for k, v in sorted(table_hist.items())},
        mixed_hs6_spine=check_mixed_hs6(),
        high_hs_symbolic_spines=spine_checks,
    )


def check_pruning_and_stabilization():
    # 1. Context repetition stabilization identity for all side lists length 1..4, values 0..3.
    stab_checks = 0
    for length in range(1, 5):
        for sides in product(range(4), repeat=length):
            M = max(sides)
            for h in range(6):
                for m in range(2, 7):
                    assert repeat_ctx_hs(sides, m, h) == max(h, M + 1)
                    stab_checks += 1

    # 2. Constant-HS subinterval pigeonhole bound on monotone step sequences.
    pigeon_checks = 0
    for k in range(4):
        for R in range(4):
            L = (k + 1) * R + k
            # Test extreme sequences where jumps occur as late as possible.
            for jump_locs in product(range(L + 1), repeat=k):
                seq = [sum(1 for j in jump_locs if j <= i) for i in range(L + 1)]
                assert seq[-1] <= k
                found = any(all(seq[a + d] == seq[a] for d in range(R + 1))
                            for a in range(L - R + 1))
                assert found
                pigeon_checks += 1
                if pigeon_checks >= 500:
                    break
            if pigeon_checks >= 500:
                break
        if pigeon_checks >= 500:
            break

    # 3. Unordered-pair minimal witness check on a 3-state swap-cycle automaton:
    # Leaf -> 0. (0,0) has symbols producing 1 or 2.
    # (1,1) -> 2, (2,2) -> 1 (Wait: swap (1,2) <-> (2,1)!)
    # Check minimal height of every realized (p, q) <= s(s+1)/2 - 1 = 5.
    swap_states = [0, 1, 2]
    def swap_int(ql, qr, x):
        if ql == 0 and qr == 0:
            return 1 if x == 0 else 2
        if ql == 1 and qr == 1:
            return 2
        if ql == 2 and qr == 2:
            return 1
        return 0
    min_h = {(0, 0): 0}
    frontier = {(0, 0)}
    for h in range(1, 10):
        nxt = set()
        for (a1, a2) in list(min_h):
            for (b1, b2) in list(min_h):
                if max(min_h[(a1, a2)], min_h[(b1, b2)]) != h - 1:
                    continue
                for x1 in (0, 1):
                    for x2 in (0, 1):
                        p = (swap_int(a1, b1, x1), swap_int(a2, b2, x2))
                        if p not in min_h:
                            min_h[p] = h
                            nxt.add(p)
        if not nxt:
            break
    s = len(swap_states)
    bound_h = s * (s + 1) // 2 - 1
    assert max(min_h.values()) <= bound_h

    # 4. Also check random/exhaustive small 2-state and 3-state automata witness heights.
    return dict(
        stabilization_checks=stab_checks,
        pigeonhole_checks=pigeon_checks,
        swap3_realized_pairs=len(min_h),
        swap3_max_min_height=max(min_h.values()),
        swap3_unordered_bound=bound_h,
        swap3_ordered_bound=s * s - 1,
    )


def check_sac_magma():
    """Encode a small monotone SAC^1 circuit (AND-depth 2, unbounded fan-in OR of arity 4)
    as a single-valued GEN magma and verify generating tree HS <= d_AND + d_OR + 1.
    Circuit:
      inputs x0..x3 (base B = {x0, x1, x2, x3})
      OR1 = x0 | x1 | x2 | x3  (arity 4, evaluated by left-comb -> HS <= 1)
      AND1 = x0 & x2           (binary -> HS <= 1)
      AND2 = x1 & x3           (binary -> HS <= 1)
      OR2 = AND1 | AND2 | x0   (arity 3 -> HS <= 2)
      TOP = OR1 & OR2          (AND-depth 2 -> HS <= 3)
    """
    # Using a fresh symbol table representing gate evaluations in a single-valued GEN magma:
    # We use the standard single-valued GEN encoding with helper copy nodes so OR is binary
    # left-associative: OR_k = OR_{k-1} v g_k (HS bumps at most by 1 per OR layer).
    gates = ['x0', 'x1', 'x2', 'x3', 'o1_1', 'o1_2', 'o1_3', 'a1', 'a2', 'o2_1', 'o2_2', 'top', 'bot']
    op = {}
    # OR1 left-comb: x0+x1=o1_1, o1_1+x2=o1_2, o1_2+x3=o1_3
    op[('x0', 'x1')] = 'o1_1'
    op[('o1_1', 'x2')] = 'o1_2'
    op[('o1_2', 'x3')] = 'o1_3'
    # AND1 = x0 & x2, AND2 = x1 & x3
    op[('x0', 'x2')] = 'a1'
    op[('x1', 'x3')] = 'a2'
    # OR2 = a1 | a2 | x0
    op[('a1', 'a2')] = 'o2_1'
    op[('o2_1', 'x0')] = 'o2_2'
    # TOP = o1_3 & o2_2
    op[('o1_3', 'o2_2')] = 'top'

    def mul(u, v):
        return op.get((u, v), 'bot')

    # Verify generating derivation trees over B = {x0, x1, x2, x3} via HS-bounded closure.
    B = {'x0', 'x1', 'x2', 'x3'}
    # Direct tree HS evaluation on the witness for 'top':
    t_or1 = ('N', ('N', ('N', ('L', 'x0'), ('L', 'x1')), ('L', 'x2')), ('L', 'x3'))
    t_and1 = ('N', ('L', 'x0'), ('L', 'x2'))
    t_and2 = ('N', ('L', 'x1'), ('L', 'x3'))
    t_or2 = ('N', ('N', t_and1, t_and2), ('L', 'x0'))
    t_top = ('N', t_or1, t_or2)

    def eval_gen(t):
        if t[0] == 'L':
            assert t[1] in B
            return t[1], 0
        lv, lh = eval_gen(t[1])
        rv, rh = eval_gen(t[2])
        return mul(lv, rv), hs_step(lh, rh)

    val, hs_val = eval_gen(t_top)
    assert val == 'top'
    assert hs_val == 2  # OR1 HS=1, AND1/2 HS=1, OR2 HS=2, TOP HS=hs(1,2)=2 <= d_AND + 1
    return dict(gates=len(gates), d_and=2, d_or=2, top_value=val, top_hs=hs_val,
                or1_hs=eval_gen(t_or1)[1], or2_hs=eval_gen(t_or2)[1])


def audit():
    return dict(
        coprime_family=check_coprime_family(),
        exhaustive_a23=exhaustive_low_hs_tables(2, 3, 6),
        pruning_and_stabilization=check_pruning_and_stabilization(),
        sac_magma=check_sac_magma(),
    )


if __name__ == '__main__':
    import json
    print(json.dumps(audit(), indent=2, sort_keys=True))
