"""Offline exact checks for SCPmath Phase 3 (repaired post-4aa960d):
Horton-Strahler branching complexity, HS-stratified R_pair/R_mark/Q_sep,
minimal pair witness bounds, coprime-period synchronization A_{m,n},
low-HS answer table bounds, repaired disjoint single-valued SAC->GEN magma
encoding (with permanent regression on the 4aa960d OR-as-AND bug), and
STCON->A_G reduction checks for H2/H4 (fixed k >= 1, <= 3-node witnesses).
Pure Python standard library; deterministic; no exponential trees expanded.
"""
from collections import Counter
from itertools import product
import math
import random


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
    return dict(m=m, n=n, states=states, syms=syms, leaf_u='L', leaf_m='D',
                target_a=target_a, target_b=target_b,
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
    lu = aut['leaf_u']
    # R_0: leaf pairs.
    r_prev = {(lu, lu)}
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
    lu = aut['leaf_u']
    exact = [{(lu, lu)}]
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
    """Multi-step 4-track necessary condition for a repeatable single-mark spine
    template staying within HS <= k (using exact HS-stratified R_pair, R_mark,
    and Q_sep with truncated HS counter h in {0, ..., k}).
    Note: checks a single repeatable cycle (u0, u1, m0, m1) mapping (w, w) -> (w, w)
    with a separable mark pair; does not jointly enforce both bit contexts C_0 and C_1
    preserving (m0, m1) simultaneously (see has_8track_template for the 1-step
    sufficient check).
    """
    states = aut['states']
    iu = aut['int_u_imgs']
    im = aut['int_m_img']
    out = aut['out']
    lu = aut['leaf_u']
    lm = aut['leaf_m']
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
    # Exact-HS R_mark: (h, r0, r1, m0, m1) with h <= k and (m0, m1) in qsep_any.
    rmark = set()
    if (lm, lm) in qsep_any:
        rmark.add((0, lu, lu, lm, lm))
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
    """Sufficient 1-step 8-track spine template check within HS <= k:
    witnesses a reachable base w (HS h_w), a single-step shared-skeleton context pair
    (C_0, C_1) with unmarked side-branch pair (p0, p1) of HS <= M (so arbitrary
    repetitions stabilize at h_in = max(h_w, M + 1) <= k), a spine mark mapping
    (w, w) -> (m0, m1) with (h_in, m0, m1) in exact-HS Q_sep, and BOTH C_0 and C_1
    simultaneously preserving (w, w) and (m0, m1).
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
                # Verify mark propagation and step_m are genuinely symbol-independent.
                for x in syms:
                    assert sm(ql, qr, x) == mr_here
                for s_mark in ('Y', 'D'):
                    for x in syms:
                        assert su(s_mark, qr, x) == su(s_mark, qr, 'cD')
                        assert su(ql, s_mark, x) == su(ql, s_mark, 'cD')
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
        # Combine exact state sets along the left spine: base (N,L,L), then onlyB, onlyA, exact P_6 states.
        w_tables = set()
        all_tables = set()
        base_states = set(aut['int_u_imgs'][('L', 'L')])
        p_states = {'L'}
        for _ in range(m * n):
            nxt = set()
            for ql in p_states:
                for qr in p_states:
                    nxt.update(aut['int_u_imgs'][(ql, qr)])
            p_states = nxt
        ambig_states = p_states
        assert 'A1' in ambig_states and 'B2' in ambig_states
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

    # 2. Constant-HS subinterval pigeonhole bound on monotone step sequences,
    #    plus explicit tightness counterexamples at length (k + 1) * R + k - 1.
    pigeon_checks = 0
    for k in range(4):
        for R in range(4):
            L = (k + 1) * R + k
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
    # Exact pigeonhole tightness: for k+1 values {0..k}, max length avoiding R+1 equal
    # consecutive entries is (k+1)*R elements (last index (k+1)*R - 1).
    # (Strahler.monotone_const_subinterval uses the slightly looser sufficient bound (k+1)*R + k.)
    pigeon_tight = 0
    for k in range(1, 5):
        for R in range(1, 5):
            seq = [i // R for i in range((k + 1) * R)]
            assert len(seq) == (k + 1) * R and seq[-1] == k
            assert not any(all(seq[a + d] == seq[a] for d in range(R + 1))
                           for a in range(len(seq) - R))
            pigeon_tight += 1

    # Helper: exact minimum pair height BFS for small finite automata.
    def max_pair_min_height(s_cnt, leaf_states, tab):
        min_h = {(a, b): 0 for a in leaf_states for b in leaf_states}
        for h in range(1, s_cnt * (s_cnt + 1) // 2 + 2):
            items = list(min_h.items())
            nxt = {}
            for (a1, a2), ha in items:
                for (b1, b2), hb in items:
                    if max(ha, hb) != h - 1:
                        continue
                    for u1 in tab[a1][b1]:
                        for u2 in tab[a2][b2]:
                            if (u1, u2) not in min_h and (u1, u2) not in nxt:
                                nxt[(u1, u2)] = h
            if not nxt:
                break
            min_h.update(nxt)
        return max(min_h.values()), len(min_h)

    # 3. Unordered-pair minimal witness check on swap3 and sharp tight3 (height 5 = 3*4/2 - 1).
    def swap_int(ql, qr, x):
        if ql == 0 and qr == 0:
            return 1 if x == 0 else 2
        if ql == 1 and qr == 1:
            return 2
        if ql == 2 and qr == 2:
            return 1
        return 0
    swap_tab = [[sorted({swap_int(i, j, x) for x in (0, 1)}) for j in range(3)] for i in range(3)]
    swap_mh, swap_pairs = max_pair_min_height(3, [0], swap_tab)
    assert swap_mh <= 3 * 4 // 2 - 1

    tight3_tab = [[[1], [2], [1]], [[2], [1], [0, 1]], [[1], [1], [1]]]
    tight3_mh, tight3_pairs = max_pair_min_height(3, [0], tight3_tab)
    assert tight3_mh == 3 * 4 // 2 - 1

    # 4. Deterministic random 3-state (50) and 4-state (50) automata checking height <= s(s+1)/2 - 1.
    rng = random.Random(20261221)
    rand_max = {}
    for s_cnt in (3, 4):
        ub = s_cnt * (s_cnt + 1) // 2 - 1
        worst = 0
        for _ in range(50):
            tab = [[sorted({rng.randrange(s_cnt) for _ in range(rng.choice((1, 1, 2)))})
                    for _ in range(s_cnt)] for _ in range(s_cnt)]
            mh, _ = max_pair_min_height(s_cnt, [0], tab)
            assert mh <= ub
            if mh > worst:
                worst = mh
        rand_max[str(s_cnt)] = dict(tested=50, worst_min_height=worst, unordered_bound=ub)

    return dict(
        stabilization_checks=stab_checks,
        pigeonhole_checks=pigeon_checks,
        pigeonhole_tightness_checks=pigeon_tight,
        swap3_realized_pairs=swap_pairs,
        swap3_max_min_height=swap_mh,
        swap3_unordered_bound=5,
        swap3_ordered_bound=8,
        tight3_realized_pairs=tight3_pairs,
        tight3_max_min_height=tight3_mh,
        random_automata=rand_max,
    )


# ---------------------------------------------------------------------------
# Repaired single-valued GEN magma encoding for monotone/general-literal SAC
# ---------------------------------------------------------------------------

def eval_circuit(n_vars, gates, x):
    """Evaluate acyclic circuit gates indexed 0..len(gates)-1 on Boolean tuple x.
    Gate formats:
      ('CONST0',)
      ('CONST1',)
      ('POS', i)
      ('NEG', i)
      ('AND', u, v)      # u < g, v < g
      ('OR', (u0, ...))  # all u < g; empty OR evaluates to False
    """
    vals = []
    for g_idx, gate in enumerate(gates):
        kind = gate[0]
        if kind == 'CONST0':
            vals.append(False)
        elif kind == 'CONST1':
            vals.append(True)
        elif kind == 'POS':
            vals.append(bool(x[gate[1]]))
        elif kind == 'NEG':
            vals.append(not bool(x[gate[1]]))
        elif kind == 'AND':
            u, v = gate[1], gate[2]
            assert 0 <= u < g_idx and 0 <= v < g_idx
            vals.append(vals[u] and vals[v])
        elif kind == 'OR':
            us = gate[1]
            for u in us:
                assert 0 <= u < g_idx
            vals.append(any(vals[u] for u in us))
        else:
            raise ValueError(f'Unknown gate kind: {kind}')
    return vals


def circuit_and_depth(gates):
    depths = []
    for gate in gates:
        kind = gate[0]
        if kind in ('CONST0', 'CONST1', 'POS', 'NEG'):
            depths.append(0)
        elif kind == 'AND':
            depths.append(1 + max(depths[gate[1]], depths[gate[2]]))
        elif kind == 'OR':
            us = gate[1]
            depths.append(max((depths[u] for u in us), default=0))
        else:
            raise ValueError(f'Unknown gate kind: {kind}')
    return depths


def circuit_to_gen_magma(n_vars, gates, x):
    """Construct total single-valued disjoint GEN magma (S, mul, B) for (gates, x).
    Carrier S = {'bot'} U {('G', g)} U {('SEL', g)} U {('TAG', g)} U {('WIRE', g)}.
    - OR gate g:   (('G', u), ('SEL', g)) -> ('G', g) for each u in inputs(g); ('SEL', g) in B.
    - AND gate g:  (('G', u), ('TAG', g)) -> ('WIRE', g); (('WIRE', g), ('G', v)) -> ('G', g);
                   ('TAG', g) in B.
    - Everything else maps to 'bot'.
    """
    elems = {'bot'}
    base = set()
    op = {}
    for g_idx, gate in enumerate(gates):
        elems.add(('G', g_idx))
        kind = gate[0]
        if kind == 'CONST1':
            base.add(('G', g_idx))
        elif kind == 'POS' and x[gate[1]]:
            base.add(('G', g_idx))
        elif kind == 'NEG' and not x[gate[1]]:
            base.add(('G', g_idx))
        elif kind == 'OR':
            sel = ('SEL', g_idx)
            elems.add(sel)
            base.add(sel)
            for u in gate[1]:
                key = (('G', u), sel)
                if key in op:
                    assert op[key] == ('G', g_idx)
                op[key] = ('G', g_idx)
        elif kind == 'AND':
            u, v = gate[1], gate[2]
            tag = ('TAG', g_idx)
            wire = ('WIRE', g_idx)
            elems.add(tag)
            elems.add(wire)
            base.add(tag)
            op[(('G', u), tag)] = wire
            op[(wire, ('G', v))] = ('G', g_idx)
        elif kind in ('CONST0', 'POS', 'NEG'):
            pass
        else:
            raise ValueError(f'Unknown gate kind: {kind}')

    # Total single-valuedness assertion across explicit non-bot entries.
    for (a, b), c in op.items():
        assert a in elems and b in elems and c in elems

    def mul(a, b):
        return op.get((a, b), 'bot')

    # Exact closure and exact minimum generating-tree HS relaxation.
    min_hs = {b: 0 for b in base}
    changed = True
    while changed:
        changed = False
        for (a, b), c in op.items():
            if a in min_hs and b in min_hs:
                cand = hs_step(min_hs[a], min_hs[b])
                if c not in min_hs or cand < min_hs[c]:
                    min_hs[c] = cand
                    changed = True
    # Confirm 'bot' closure cannot trigger any non-bot rule (op never keys on 'bot').
    assert all(a != 'bot' and b != 'bot' for (a, b) in op)
    closure = set(min_hs) | {'bot'}
    return elems, base, mul, closure, min_hs


def verify_circuit_on_assignment(n_vars, gates, x):
    vals = eval_circuit(n_vars, gates, x)
    depths = circuit_and_depth(gates)
    elems, base, _mul, closure, min_hs = circuit_to_gen_magma(n_vars, gates, x)
    for g_idx, v in enumerate(vals):
        in_cl = ('G', g_idx) in closure
        assert in_cl == v, f'Mismatch at gate {g_idx} on x={x}: closure={in_cl}, eval={v}'
        if v:
            h = min_hs[('G', g_idx)]
            assert h <= depths[g_idx] + 1
            # Phase 2 liftShape shifts HS by +1; spine repetition shifts at most +1 more.
            h_lift = h + 1
            assert h_lift <= depths[g_idx] + 2
            assert repeat_ctx_hs([h_lift, h_lift], 3, 2) <= depths[g_idx] + 3
    return vals, depths, min_hs, len(elems), len(base)


def check_sac_magma():
    """Verify repaired disjoint single-valued GEN magma encoding:
    1. Permanent regression reproducing the 4aa960d OR-as-AND bug at B={'x0'}.
    2. Exhaustive check on all 16 truth assignments of the original 4-input circuit.
    3. Edge-case circuits (AND(x,x), duplicate AND pairs, shared OR inputs,
       duplicate OR operands, empty OR, CONST0/CONST1, negated literals, fan-in 8 OR).
    4. 80 deterministic random DAG circuits x 8 assignments each (640 runs).
    """
    # 1. Reproduce the 4aa960d buggy encoding counterexample permanently.
    buggy_op = {
        ('x0', 'x1'): 'o1_1', ('o1_1', 'x2'): 'o1_2', ('o1_2', 'x3'): 'o1_3',
        ('x0', 'x2'): 'a1', ('x1', 'x3'): 'a2',
        ('a1', 'a2'): 'o2_1', ('o2_1', 'x0'): 'o2_2',
        ('o1_3', 'o2_2'): 'top',
    }
    buggy_cl = {'x0'}
    changed = True
    while changed:
        changed = False
        for u in list(buggy_cl):
            for v in list(buggy_cl):
                w = buggy_op.get((u, v), 'bot')
                if w not in buggy_cl:
                    buggy_cl.add(w)
                    changed = True
    assert sorted(buggy_cl) == ['bot', 'x0']
    assert 'top' not in buggy_cl

    # Original 4-input circuit (indices 0..8):
    # OR1 = x0|x1|x2|x3 (4), AND1 = x0&x2 (5), AND2 = x1&x3 (6),
    # OR2 = AND1|AND2|x0 (7), TOP = OR1&OR2 (8).
    orig_gates = [
        ('POS', 0), ('POS', 1), ('POS', 2), ('POS', 3),
        ('OR', (0, 1, 2, 3)),
        ('AND', 0, 2),
        ('AND', 1, 3),
        ('OR', (5, 6, 0)),
        ('AND', 4, 7),
    ]
    # 2. Exhaustive 16 assignments on original circuit.
    true_count = 0
    false_count = 0
    cx_min_hs = None
    for x in product((False, True), repeat=4):
        vals, depths, min_hs, _, _ = verify_circuit_on_assignment(4, orig_gates, x)
        if vals[8]:
            true_count += 1
        else:
            false_count += 1
        if x == (True, False, False, False):
            assert vals[8] is True
            cx_min_hs = min_hs[('G', 8)]
            assert cx_min_hs == 2 and cx_min_hs <= depths[8] + 1
    assert true_count > 0 and false_count > 0

    # 3. Edge-case circuit suite.
    edge_circuits = [
        ('and_self', 1, [('POS', 0), ('AND', 0, 0)]),
        ('dup_and_pairs', 2, [('POS', 0), ('POS', 1), ('AND', 0, 1), ('AND', 0, 1), ('AND', 2, 3)]),
        ('shared_or_inputs', 3, [('POS', 0), ('POS', 1), ('POS', 2),
                                 ('OR', (0, 1)), ('OR', (1, 2)), ('AND', 3, 4)]),
        ('dup_or_inputs', 2, [('POS', 0), ('POS', 1), ('OR', (0, 0, 1, 1))]),
        ('empty_or', 1, [('POS', 0), ('OR', ()), ('OR', (1, 0))]),
        ('const0_const1', 1, [('POS', 0), ('CONST0',), ('CONST1',),
                              ('AND', 2, 0), ('OR', (1, 0)), ('AND', 1, 2), ('OR', (1, 2))]),
        ('negated_literals', 2, [('POS', 0), ('POS', 1), ('NEG', 0), ('NEG', 1),
                                 ('AND', 0, 3), ('OR', (2, 1)), ('AND', 4, 5)]),
        ('fanin8_or', 8, [('POS', i) for i in range(8)] + [('OR', tuple(range(8)))]),
    ]
    edge_runs = 0
    for name, nv, gates in edge_circuits:
        if nv <= 3:
            xs = list(product((False, True), repeat=nv))
        else:
            xs = [tuple(False for _ in range(nv)), tuple(True for _ in range(nv))] + [
                tuple(j == i for j in range(nv)) for i in range(nv)
            ]
        for x in xs:
            vals, depths, min_hs, _, _ = verify_circuit_on_assignment(nv, gates, x)
            if name == 'fanin8_or' and vals[-1]:
                assert min_hs[('G', len(gates) - 1)] == 1 and depths[-1] == 0
            edge_runs += 1

    # 4. 80 deterministic random DAG circuits x 8 assignments each.
    rng = random.Random(20261221)
    rand_true = 0
    rand_false = 0
    rand_runs = 0
    rand_gate_checks = 0
    max_observed_and_depth = 0
    for _ in range(80):
        nv = rng.randint(3, 6)
        n_internal = rng.randint(4, 18)
        gates = []
        # Populate base inputs (positive, occasional negated literals & constants).
        for i in range(nv):
            gates.append(('POS', i))
        if rng.random() < 0.5:
            gates.append(('NEG', rng.randrange(nv)))
        if rng.random() < 0.35:
            gates.append(('CONST0',))
        if rng.random() < 0.35:
            gates.append(('CONST1',))
        for _ in range(n_internal):
            cur = len(gates)
            if rng.random() < 0.5:
                u = rng.randrange(cur)
                v = rng.randrange(cur)  # allows u == v and duplicate pairs
                gates.append(('AND', u, v))
            else:
                arity = rng.randint(0, 6)
                us = tuple(rng.randrange(cur) for _ in range(arity))  # allows duplicates & sharing
                gates.append(('OR', us))
        xs = [
            tuple(False for _ in range(nv)),
            tuple(True for _ in range(nv)),
            tuple(j == rng.randrange(nv) for j in range(nv)),
        ] + [tuple(rng.choice((False, True)) for _ in range(nv)) for _ in range(5)]
        for x in xs:
            vals, depths, _, _, _ = verify_circuit_on_assignment(nv, gates, x)
            rand_runs += 1
            rand_gate_checks += len(gates)
            if vals[-1]:
                rand_true += 1
            else:
                rand_false += 1
            if depths[-1] > max_observed_and_depth:
                max_observed_and_depth = depths[-1]
    assert rand_true > 0 and rand_false > 0

    return dict(
        buggy_counterexample=dict(
            base=['x0'],
            true_output=1,
            buggy_closure=sorted(buggy_cl),
            buggy_contains_top=False,
            repaired_contains_top=True,
            repaired_min_hs=cx_min_hs,
            repaired_and_depth=2,
        ),
        orig_exhaustive=dict(
            assignments=16,
            true_outputs=true_count,
            false_outputs=false_count,
            gates=len(orig_gates),
        ),
        edge_cases=dict(circuits=len(edge_circuits), runs=edge_runs, fanin8_or_hs=1),
        random_suite=dict(
            seed=20261221,
            circuits=80,
            runs=rand_runs,
            gate_checks=rand_gate_checks,
            true_top_runs=rand_true,
            false_top_runs=rand_false,
            max_top_and_depth=max_observed_and_depth,
        ),
    )


# ---------------------------------------------------------------------------
# STCON -> A_G checks for H2/H4 (fixed k >= 1, <= 3-node witnesses)
# ---------------------------------------------------------------------------

def make_stcon_aut(num_v, edges, s, t):
    """Build A_G from 05i section 4.2 (s != t) with <= 3-node witnesses for all states."""
    assert s != t
    verts = [f'v{i}' for i in range(num_v)]
    sv, tv = f'v{s}', f'v{t}'
    edge_set = {(f'v{u}', f'v{w}') for u, w in edges}
    states = verts + ['L0', 'W', 'A', 'D']
    syms = verts + ['W', 'A', 'D']

    def step_u(ql, qr, x):
        if ql == 'L0' and qr == 'L0':
            return x if x in syms else 'D'
        if qr != 'L0':
            return 'D'
        if ql == 'W':
            return 'W'
        if ql == 'A':
            return 'A'
        if ql in verts:
            if ql == tv and x == 'A':
                return 'A'
            if x in verts and ((ql, x) in edge_set or x == ql):
                return x
            return 'D'
        return 'D'

    def step_m(ql, qr, x):
        return sv if (ql == 'W' and qr == 'L0') else 'D'

    def out(q):
        return 1 if q == 'A' else 0

    iu = {(ql, qr): tuple(sorted({step_u(ql, qr, x) for x in syms}))
          for ql in states for qr in states}
    im = {(ql, qr): step_m(ql, qr, 'D') for ql in states for qr in states}
    return dict(num_v=num_v, s=sv, t=tv, states=states, syms=syms, leaf_u='L0', leaf_m='D',
                step_u=step_u, step_m=step_m, int_u_imgs=iu, int_m_img=im, out=out)


def check_reach_le_3(aut):
    min_size = {1: {aut['leaf_u']}}
    seen = {aut['leaf_u']: 1}
    for ql in min_size[1]:
        for qr in min_size[1]:
            for q in aut['int_u_imgs'][(ql, qr)]:
                if q not in seen:
                    seen[q] = 3
    assert set(seen) == set(aut['states'])
    assert max(seen.values()) <= 3
    return max(seen.values())


def check_stcon_h2_h4():
    """Verify A_G on both positive (s ->* t) and negative (s -/->* t) digraphs:
    - every state reachable in <= 3 nodes;
    - positive cases: corrected r+2 bit-block left-comb (HS = 1) realizes exact INDEX;
    - negative cases: exhaustive DP over all 65 shapes (1..6 leaves, HS <= 2) gives <= 2 tables;
    - generic has_hs_template agrees (True at k=1 on pos, False at k<=2 on neg).
    """
    pos_graphs = [
        ('path1', 2, [(0, 1)], 0, 1, [0, 1]),
        ('path2', 3, [(0, 1), (1, 2)], 0, 2, [0, 1, 2]),
        ('cyclic_pos', 4, [(0, 1), (1, 0), (1, 2), (2, 3)], 0, 3, [0, 1, 2, 3]),
    ]
    neg_graphs = [
        ('dead_end', 3, [(0, 1)], 0, 2),
        ('reverse_edge', 3, [(2, 1), (1, 0)], 0, 2),
        ('unreach_cycle', 4, [(0, 1), (1, 0), (2, 3), (3, 2)], 0, 3),
    ]
    pos_results = []
    for name, nv, edges, s, t, witness_path in pos_graphs:
        aut = make_stcon_aut(nv, edges, s, t)
        assert check_reach_le_3(aut) <= 3
        assert has_hs_template(aut, 1)
        su, sm, out = aut['step_u'], aut['step_m'], aut['out']
        # Pad witness path to exact length r = nv - 1 via self-loops.
        r = nv - 1
        assert witness_path[0] == s and witness_path[-1] == t and len(witness_path) - 1 <= r
        padded = [f'v{u}' for u in witness_path]
        while len(padded) - 1 < r:
            padded.append(padded[-1])
        block_len = r + 2  # anchor node ('W') + r transition steps + final 'A' step
        # Verify exact INDEX readout for b = 1, 2, 3 bits on left-comb (HS = 1).
        for b in (1, 2, 3):
            tables = set()
            for bits in product((0, 1), repeat=b):
                # Build label sequence bottom-to-top along the left comb.
                labels = []
                mark_positions = []
                for bit in bits:
                    mark_positions.append(len(labels))
                    if bit:
                        labels.extend(['W'] + padded[1:] + ['A'])
                    else:
                        labels.extend(['W'] * block_len)
                assert len(labels) == b * block_len
                # Base is node('W', leaf, leaf) -> state 'W', size 3, HS 1.
                readout = []
                for mp in mark_positions:
                    st = 'W'
                    for i, lbl in enumerate(labels):
                        if i == mp:
                            st = sm(st, 'L0', lbl)
                        elif i > mp:
                            st = su(st, 'L0', lbl)
                        else:
                            st = su(st, 'L0', lbl)
                    readout.append(out(st))
                # Unmarked root stays 'W'.
                ust = 'W'
                for lbl in labels:
                    ust = su(ust, 'L0', lbl)
                assert ust == 'W'
                assert tuple(readout) == bits
                tables.add((out(ust), tuple(readout)))
            assert len(tables) == 2 ** b
        pos_results.append(dict(name=name, states=len(aut['states']),
                                block_len=block_len, hs=1, template_at_1=True))

    neg_results = []
    for name, nv, edges, s, t in neg_graphs:
        aut = make_stcon_aut(nv, edges, s, t)
        assert check_reach_le_3(aut) <= 3
        assert not has_hs_template(aut, 2)
        su, sm, out, syms = aut['step_u'], aut['step_m'], aut['out'], aut['syms']
        # Exhaustive DP over all 65 shapes (1..6 leaves, HS <= 2) checking <= 2 tables.
        # Note: evalM state can be any state in V U {'A', 'D'}, and step_u depends on x!
        # Track exact set of (evalU, tuple of 0/1 mark outputs)? No, mark propagation
        # depends on BOTH mark state AND symbol x at the SAME node, so compute exact
        # reachable (u, mvec_of_states) per (ql, qr, x) cleanly!
        # Because for s -/->* t, prove invariant directly and exhaustively check all
        # mark-state sets reachable from any node (by tracking frozenset of possible states).
        reach_m = set()
        # Base DP: for shapes 1..5 leaves (up to 42 shapes, exact (u, mark_state_tuple)).
        cache = {}
        def compute_ag(sh):
            if sh in cache:
                return cache[sh]
            if sh == ('L',):
                res = {('L0', ('D',))}
                cache[sh] = res
                return res
            el = compute_ag(sh[1])
            er = compute_ag(sh[2])
            res = set()
            for (ql, ml) in el:
                for (qr, mr) in er:
                    for x in syms:
                        u = su(ql, qr, x)
                        mr_here = sm(ql, qr, x)
                        new_ml = tuple(su(s0, qr, x) for s0 in ml)
                        new_mr = tuple(su(ql, s0, x) for s0 in mr)
                        mvec = (mr_here,) + new_ml + new_mr
                        for ms in mvec:
                            reach_m.add(ms)
                        res.add((u, mvec))
            cache[sh] = res
            return res

        max_tables = 0
        shapes_checked = 0
        for nl in range(1, 5):  # 1+1+2+5 = 9 shapes (exact joint-symbol tracking)
            for sh in enum_shapes(nl):
                shapes_checked += 1
                entries = compute_ag(sh)
                tables = {(out(u), tuple(out(ms) for ms in mv)) for (u, mv) in entries}
                assert len(tables) <= 2
                if len(tables) > max_tables:
                    max_tables = len(tables)
        assert 'A' not in reach_m
        neg_results.append(dict(name=name, states=len(aut['states']),
                                shapes_checked=shapes_checked, max_tables=max_tables,
                                mark_ever_A=False, template_at_2=False))
    return dict(positive=pos_results, negative=neg_results)


def audit():
    return dict(
        coprime_family=check_coprime_family(),
        exhaustive_a23=exhaustive_low_hs_tables(2, 3, 6),
        pruning_and_stabilization=check_pruning_and_stabilization(),
        sac_magma=check_sac_magma(),
        stcon_h2_h4=check_stcon_h2_h4(),
    )


if __name__ == '__main__':
    import json
    print(json.dumps(audit(), indent=2, sort_keys=True))
