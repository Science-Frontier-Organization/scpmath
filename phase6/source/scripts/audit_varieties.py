"""Independent finite checks for Va1--6, Python 3.12 standard library."""
from itertools import product, combinations, combinations_with_replacement, permutations
from functools import reduce, lru_cache
from collections import Counter
from operator import xor, and_, or_
import json

def projections():
    # All single patterns on two bits, all families with zero, one or two terms.
    n=2
    universe=range(1<<n)
    masks=[sum(1<<x for x in universe
               if all(v==-1 or (x>>j)&1==v for j,v in enumerate(t)))
           for t in product([-1,0,1], repeat=n)]
    families=[c for k in range(3) for c in combinations(masks,k)]
    def all_sums(f):
        return tuple(reduce(xor,(a for i,a in enumerate(f) if z>>i&1),0)
                     for z in range(1<<len(f)))
    def values(f):
        return tuple(sum(m>>j&1 for m in f) for j in universe)
    data={f:(reduce(or_,f,0),all_sums(f),values(f)) for f in families}
    c=Counter()
    for p in (1,2,3):
        for fs in product(families,repeat=p):
            supports,spaces,counts=zip(*(data[f] for f in fs))
            D=reduce(and_,supports)
            c['systems']+=1
            if not D:
                c['empty']+=1
                continue
            if all(not (D>>x&1 and D>>(x^(1<<j))&1) for x in universe for j in range(n)):
                simple={reduce(and_,q) for q in product(*fs)}-{0}
                assert simple=={1<<x for x in universe if D>>x&1}
                c['sensitive_nonempty']+=1
            if all(all(a==1 for a in row) for x,row in enumerate(zip(*counts)) if D>>x&1):
                assert reduce(and_,[reduce(xor,f) for f in fs])==D
                c['unambiguous_nonempty']+=1
            hits=[0]*len(universe)
            for sys in product(*spaces):
                m=reduce(and_,sys)
                assert not m&~D
                for x in universe: hits[x]+=(m>>x)&1
            total=1<<sum(map(len,fs))
            assert all((v<<p)==total*((D>>x)&1) for x,v in enumerate(hits))
            c['coefficient_choices_nonempty']+=total
    return dict(c)

# Matrices over F2[t]/t^2. Encode each entry a+bt by a+2b.
def times(x,y):
    return (x*y)&3 if not ((x&1) and (y&1)) else 1^((x^y)&2)

def mul(X,Y):
    return tuple(tuple(reduce(xor,(times(a,b) for a,b in zip(v,w))) for w in zip(*Y))
                 for v in X)

def det(M):
    return reduce(xor,[reduce(times,(M[i][j] for i,j in enumerate(p))) for p in permutations(range(len(M)))])

def matrices():
    # Three bits per block. h=xy+z, w=3, all three blocks enumerated.
    def mat(x,y,z):
        return ((1,x,z),(0,1,y),(2,0,1))
    rows=[]
    signs=[]
    corr=Counter()
    base=tuple(product([0,1],repeat=3))
    for seq in product(base,repeat=3):
        M=reduce(mul,[mat(*b) for b in seq])
        h=sum((x*y)^z for x,y,z in seq)&1
        assert det(M)==1+2*h
        P=tuple(tuple(x&1 for x in r) for r in M)
        Q=tuple(tuple(x>>1 for x in r) for r in M)
        assert all(P[i][j]==int(i==j) for i in range(3) for j in range(i+1))
        # The inverse is P^3 for 3x3 unitriangular binary matrices.
        Pi=mul(mul(P,P),P)
        assert sum(mul(Pi,Q)[i][i] for i in range(3))%2==h
        code=sum(v<<i for i,v in enumerate(x for row in M for x0 in row for x in (x0&1,x0>>1)))
        rows.append(code)
        signs.append(1-2*h)
        corr[(P,h)]+=1
    anf=rows[:]
    for j in range(9):
        for i in range(512):
            if i>>j&1: anf[i]^=anf[i^(1<<j)]
    assert all(all(((i>>j)&7).bit_count()<=1 for j in (0,3,6))
               for i,v in enumerate(anf) if v)
    # Walsh transform on the 18 coefficients checks the correlation claim.
    W=[0]*(1<<18)
    for a,s in zip(rows,signs): W[a]+=s
    for j in range(18):
        for k in range(0,len(W),2<<j):
            for i in range(k,k+(1<<j)):
                m=i+(1<<j)
                W[i],W[m]=W[i]+W[m],W[i]-W[m]
    peak=max(map(abs,W))
    assert peak*8>=len(rows)
    return dict(points=len(rows),fibers=len(corr),peak_numerator=peak,
                correlation_denominator=len(rows),anf_monomials=sum(bool(x) for x in anf))

def histograms():
    out=[]
    for ell,b in [(1,5),(2,4),(3,3)]:
        vals=range(1<<ell)
        tables=list(combinations_with_replacement(vals,b))
        def targets(v,tab):
            return tuple(sorted((x^v).bit_length() for x in tab))
        @lru_cache(None)
        def scan(v,seq,quota):
            # Enumerate all timed choices of skips or one literal. No first-difference check.
            if not seq: return int(not quota)
            count=0
            for j in sorted(set(quota)):
                if not j or ((seq[0]^v)>>(j-1))&1:
                    index=quota.index(j)
                    count+=scan(v,seq[1:],quota[:index]+quota[index+1:])
            return count
        planned={t:tuple(targets(v,t) for v in vals) for t in tables}
        checks=0
        for seq in product(vals,repeat=b):
            true=tuple(sorted(seq))
            for tab in tables:
                total=1
                for v,c in enumerate(planned[tab]):
                    total*=scan(v,seq,c)
                    if not total: break
                assert total==int(tab==true)
                checks+=1
            for z in seq:
                assert Counter((z^v).bit_length() for v in vals)=={0:1,**{j:1<<(j-1) for j in range(1,ell+1)}}
        out.append(dict(blocks=b,length=ell,table_checks=checks,scan_cases=scan.cache_info().currsize))
    return out

if __name__=='__main__':
    print(json.dumps(dict(projections=projections(),matrices=matrices(),histograms=histograms()),
                     indent=2,sort_keys=True))
