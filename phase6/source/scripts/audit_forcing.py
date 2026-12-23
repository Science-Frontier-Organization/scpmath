"""Independent finite checks of segment forcing, retained coordinates and addresses."""
import itertools as it
import json
import random
from math import comb

SEED = 621422
rng = random.Random(SEED)


def walk_test():
    """Random directed multigraphs with cycles. Each present edge reads one cell or is free."""
    vals = {'seed': SEED, 'graphs': 0, 'walks': 0, 'cuts': 0, 'forced': 0, 'multiple_forcers': 0}
    for _ in range(320):
        n, s, t = 6, 0, 5
        edges = [(i, i+1, rng.randrange(4)) for i in range(5)]
        edges += [(rng.randrange(n), rng.randrange(n), rng.randrange(-1, 4)) for _ in range(6)]
        def reachable(skip):
            a = [{i} for i in range(n)]
            for u, v, c in edges:
                if c != skip:
                    a[u].add(v)
            for k in range(n):
                for i in range(n):
                    if k in a[i]:
                        a[i].update(a[k])
            return a
        comp = [reachable(c) for c in range(4)]
        must = [c for c in range(4) if t not in comp[c][s]]
        if not must:
            continue
        vals['graphs'] += 1
        todo = [(s,)]
        while todo:
            w = todo.pop()
            if w[-1] == t:
                vals['walks'] += 1
                for mask in range(1 << (len(w)-2)):
                    ends = [s] + [v for i,v in enumerate(w[1:-1]) if mask>>i & 1] + [t]
                    vals['cuts'] += 1
                    for c in must:
                        k = sum(v not in comp[c][u] for u,v in zip(ends, ends[1:]))
                        assert k > 0
                        vals['forced'] += 1
                        vals['multiple_forcers'] += int(k > 1)
            if len(w) < 7:
                todo.extend(w+(v,) for v in set(v for u,v,c in edges if u == w[-1]))
    assert vals['multiple_forcers']
    return vals


def mul(a,b,red):
    m = 1 << (red.bit_length()-1)
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & m:
            a ^= red
    return c


def basis_test(u):
    q = 1 << u
    n,m,k,ell = 4*q*q,q*q,q//2,4*u
    red = {1:0b10011,2:0b100011101}[u]
    for i in range(1,1<<ell):
        assert set(mul(i,j,red) for j in range(1<<ell)) == set(range(1<<ell))
    def col(v,b):
        # sum_h b * (a_v * z_i)^h; the map is transposed in the paper
        g = 0
        for i in range(q):
            z = mul(i,v,red)
            y = 0
            for h in range(k):
                y = b ^ mul(z,y,red)
            for t in range(4):
                w = y >> (u*t) & (q-1)
                for a in range(q):
                    g = (g<<1) | ((a&w).bit_count() & 1)
        return g
    bank = [[col(i,b) for b in range(1<<ell)] for i in range(m)]
    for C in bank:
        for a,b in it.product(range(len(C)),repeat=2):
            assert C[a^b] == C[a]^C[b]
    hist = {}
    for b in bank:
        for x in b[1:]:
            d=x.bit_count()
            hist[d]=hist.get(d,0)+1
    if k>=2:
        for row,col0 in it.combinations(bank,2):
            for x in row[1:]:
                for y in col0[1:]:
                    d = (x^y).bit_count()
                    hist[d] = hist.get(d,0)+1
    assert min(hist) >= n//16
    assert sum(hist.values()) == sum(comb(m,i)*((1<<ell)-1)**i for i in range(1,k+1))
    return dict(n=n,m=m,j=k,minimum=min(hist),histogram=hist,nonzero_combinations=sum(hist.values()))


def restriction_test():
    """Check the combined-lists bound with arbitrarily varying forced choices."""
    n,m,j,ell = 9,3,2,2
    # independent rows after erasing any one of the first six columns
    rows = [1<<i | (1<<6) | ((i%3+1)<<7) for i in range(6)]
    def addr(x,v):
        return sum(((x & rows[ell*v+t]).bit_count()&1)<<t for t in range(ell))
    def tup(x,U):
        return tuple(addr(x,v) for v in U)
    data = [tup(x,range(m)) for x in range(1<<n)]
    cnt = dict(U=0,groups=0,lists=0,children=0,successful=0)
    for coords in it.combinations(range(n),6):
        U = sum(1<<i for i in coords)
        free = [x for x in range(1<<n) if not x & ~U]
        if any(len(set(tup(x,J) for x in free)) != 1<<(ell*j)
               for J in it.combinations(range(m),j)):
            continue
        cnt['U'] += 1
        for fixed in (x for x in range(1<<n) if not x&U):
            cnt['groups'] += 1
            for _ in range(13):
                # An arbitrary collection of alternative segments avoiding U
                # all of which are usable in this entire fibre.
                alternatives = [set(rng.sample(range(m<<ell),rng.randint(1,6)))
                                for _ in range(rng.randint(1,3))]
                common = set.intersection(*alternatives)
                A=min(map(len,alternatives))
                number=0
                for x in free:
                    ds = data[x+fixed]
                    k = sum((v<<ell)+a in common for v,a in enumerate(ds))
                    number += int(k>=j)
                cnt['lists'] += len(alternatives)
                cnt['children'] += len(free)
                cnt['successful'] += number
                assert number * (1 << (j*ell)) <= len(free)*comb(A,j)
    assert cnt['successful'] and cnt['U']>1
    return cnt


if __name__=="__main__":
    print(json.dumps(dict(walks=walk_test(), addresses=[basis_test(i) for i in (1,2)],
                          retained=restriction_test()),indent=2,sort_keys=True))
