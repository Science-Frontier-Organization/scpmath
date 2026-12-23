"""Finite independent stress tests for the binary read-once argument."""
import itertools as it
from math import comb
import json
import random
from decimal import Decimal, localcontext

SEED = 6221500
rng = random.Random(SEED)


def rank_hist(mask,n):
    """Greedy basis of Boolean monomial restrictions over GF(2), by degree."""
    bs = {}
    h=[0]*(n+1)
    for k in sorted(range(1<<n),key=int.bit_count):
        u = mask & sum(1<<i for i in range(1<<n) if i&k==k)
        while u and u.bit_length() in bs:
            u ^= bs[u.bit_length()]
        if u:
            bs[u.bit_length()]=u
            h[k.bit_count()]+=1
    assert sum(h)==mask.bit_count()
    return h


def polynomial_test():
    c = 0
    for n in range(5):
        for mask in range(1<<(1<<n)):
            h=rank_hist(mask,n)
            for t in (0.03,0.4,0.92):
                from math import log2
                assert sum(x*t**i for i,x in enumerate(h))+1e-10 >= mask.bit_count()**log2(1+t)
            c+=1
    # Hilbert coefficient totals for triangular labels, including non-private decision lists.
    cases=0
    for _ in range(600):
        n=rng.randint(1,6)
        q=rng.randint(0,n)
        cube=(1<<(1<<n))-1
        D=rng.randint(1,cube)
        remain=D
        group=[]
        for _ in range(15):
            a=sum(1<<i for i in rng.sample(range(n),q))
            v=rng.randrange(1<<n)&a
            m=remain & sum(1<<i for i in range(1<<n) if i&a==v)
            if m:
                group.append(m)
                remain ^=m
        if remain:
            group.append(remain)
        wh=rank_hist(D,n)
        parts=[rank_hist(g,n) for g in group]
        for k in range(q,n+q+1):
            assert sum(wh[:k+1])>=sum(sum(h[:k-q+1]) for h in parts)
        cases+=1
    return dict(cube_subsets=c,triangular_tests=cases)


def splice_test():
    """All choices of three paths of length four in an even-parity language."""
    n=4
    ps=list(it.permutations(range(n)))
    pos=[i for i in range(1<<n) if not i.bit_count()%2]
    # At most three words forbid every rectangle with two choices on both sides.
    keep=tried=cuts=priv=0
    for X,pieces in (((0,3,5),(0,0,1,1)),((0,3,12),(0,1,2,2)),
                     ((0,3),(0,1,2,3)),((0,15),(0,1,2,3))):
        p=max(pieces)+1
        for paths in it.product(ps,repeat=len(X)):
            tried+=1
            ok=True
            for a in it.product(range(len(X)),repeat=p):
                visits=[(paths[i][t],X[i]>>paths[i][t]&1)
                        for t,i in enumerate(a[j] for j in pieces)]
                binds=dict(visits)
                if any(binds[v]!=b for v,b in visits):
                    continue
                if len(binds)!=n or sum(b<<v for v,b in binds.items()) not in X:
                    ok=False
                    break
            if not ok:
                continue
            keep+=1
            for I in range(1<<p):
                cuts+=1
                P=[]
                for i,x in enumerate(X):
                    a=sum(1<<v for t,v in enumerate(paths[i]) if I>>pieces[t]&1)
                    P.append((a,x&a))
                for j,(a,y) in enumerate(P):
                    for h,x in enumerate(X):
                        if x&a==y:
                            assert P[h]==P[j]
                            priv+=1
                    L={v for u,v in P if u==a}
                    R={x&~a for (u,v),x in zip(P,X) if u==a}
                    assert min(len(L),len(R))<2
                    assert all((y|z) in X for y,z in it.product(L,R))
    assert keep and priv
    return dict(path_systems=tried,sound_systems=keep,subsets=cuts,privacy=priv,positive_reference=pos)


def inc_test():
    # all rational small grids, including all 3-way object masses
    cases=steps=0
    for a in range(1,17):
        for b in range(1,17):
            u,v=a/16,b/16
            w=((1-u)*(1-v),u*(1-v),v*(1-u))
            for x in range(2,17):
                for y in range(2,17-x):
                    p=((16-x-y)/16,x/16,y/16)
                    if any(x>0 and y==0 for x,y in zip(p,w)):
                        continue
                    assert any(x>=2**-12 and x>=(1+1/512)*y for x,y in zip(p,w))
                    cases+=1
    with localcontext() as ctx:
        ctx.prec=120
        two=Decimal(2)
        log=lambda x:x.ln()/two.ln()
        gamma=two**-40
        eta=two**-28
        d=gamma**2/16
        beta=d/32
        kap=two**-100
        t=two**(1-gamma/8)-1
        assert -log(t)<=gamma/4+gamma**2/16
        assert kap*log(Decimal(1).exp()/kap)<d/8
        assert gamma*2*(log(Decimal(1).exp()/2/gamma)+1)<eta
        assert two**-14*log(1+two**-9)-d-2*gamma > eta
        assert (two**-10+eta)*216<1
        r=int(10/beta)
        assert beta*r*r>r+4+log(Decimal(3))
        steps+=6
    return dict(quadrants=cases,large_parameter_inequalities=steps,min_r=str(r))


def addr_test():
    def ext(i,k):
        s=3**k
        i%=3*s
        return 1<<i if i<2*s else (1<<(i-2*s))^(1<<(i-s))
    def mult(x,y,k):
        c=0
        for i in range(x.bit_length()):
            for j in range(y.bit_length()):
                if (x>>i)&(y>>j)&1:
                    c^=ext(i+j,k)
        return c
    v=0
    for k in range(2):
        m=2*3**k
        for a in range(1,1<<m):
            assert {mult(a,b,k) for b in range(1<<m)}==set(range(1<<m))
            v+=1
    # 4-wise independence in GF(4), by actual enumeration of all degree <=3 polynomials.
    images=set()
    for a in it.product(range(4),repeat=4):
        def ev(x):
            y=0
            for s in reversed(a):
                y=mult(y,x,0)^s
            return y
        images.add(tuple(ev(x) for x in range(4)))
    assert len(images)==4**4
    return dict(nonzero_field_elements_checked=v,vandermonde_images=len(images))


if __name__=="__main__":
    print(json.dumps(dict(seed=SEED,polynomial=polynomial_test(),splice=splice_test(),
                          counting=inc_test(),extension=addr_test()),sort_keys=True,indent=2))
