"""Finite checks of Ct2-5. XOR is integer bitwise addition over F2."""
import json
from collections import Counter
from itertools import combinations, product


def shift(f,k,a,b):
    return sum((((f>>(i^a))&1)^b)<<i for i in range(1<<k))


def norm(f,k,a):
    return shift(f,k,a,(f>>a)&1)


def affine(k,s,b):
    return sum((((s&x).bit_count()&1)^b)<<x for x in range(1<<k))


def allowed(D,k,C):
    return sum(1<<a for a in range(1<<k) if norm(D,k,a) in C)


def orbits():
    counts={}
    for k in range(4):
        m=1<<k
        orbs={tuple(sorted({norm(f,k,a) for a in range(m)}))
              for f in range(0,1<<m,2)}
        all_c=all_t=0
        exact=Counter()
        for orbit in sorted(orbs):
            f=orbit[0]
            for q in range(1,min(4,len(orbit))+1):
                for C in combinations(orbit,q):
                    all_c+=1
                    U=allowed(f,k,C)
                    slopes=[(s,c) for s in range(m) for c in range(2)
                            if not ((affine(k,s,c)^f)&U)]
                    exact[q,bool(slopes)]+=1
                    if q<=3:
                        assert slopes
                    if q==4 and k==2:
                        assert not slopes
                    if slopes:
                        s,c=slopes[0]
                        for p,z in product(range(m),range(2)):
                            D=shift(f,k,p,z)
                            c1=c^z^((p&s).bit_count()&1)
                            assert not ((affine(k,s,c1)^D)&allowed(D,k,C))
                            all_t+=1
        counts[k]=dict(orbits=len(orbs), subcatalogues=all_c, shifts=all_t,
                       affine_extensions={str(q):t for q,t in sorted(exact.items())})
    return counts


def decoded(D):
    minority=D.bit_count()==3
    if D.bit_count() not in (1,3):
        return None
    diff=((D^15) if minority else D).bit_length()-1
    return 3^diff,int(minority)


def check_4():
    # One nonlinear gate on two sources, another reading the first source and this gate.
    expected={}
    checked=cases=0
    orbit=sorted({norm(8,2,a) for a in range(4)})
    assert orbit==[2,4,8,14]
    for e,f in product(orbit,repeat=2):
        raw={(x,y,shift(e,2,x+2*y,v),shift(f,2,x+2*v,z)):z
             for x,y,v,z in product(range(2),repeat=4)}
        expected[e,f]=raw
        for a,b,m,n in product(range(2),range(2),range(16),range(16)):
            i,j=decoded(m),decoded(n)
            accept=None
            if i and j:
                p,u=i
                q,w=j
                # With f=ab, only the minority location 3 is positive.
                i0,u0=decoded(e)
                j0,w0=decoded(f)
                p^=i0
                q^=j0
                u^=u0
                w^=w0
                if p==a+2*b and q==a+2*u:
                    accept=w
            assert accept==raw.get((a,b,m,n))
            checked+=1
    for i,j in product(orbit,repeat=2):
        C=[v for v in orbit if v!=i]
        E=[v for v in orbit if v!=j]
        predicted={}
        for c,d in product(C,E):
            predicted.update(expected[c,d])
        assert len(predicted)==9*16
        for a,b,m,n in product(range(2),range(2),range(16),range(16)):
            u=(m>>(a+2*b))&1
            w=(n>>(a+2*u))&1
            entry=w if norm(m,2,a+2*b) in C and norm(n,2,a+2*u) in E else None
            assert entry==predicted.get((a,b,m,n))
            cases+=1
    return dict(single_reference=checked, three_types=cases)


def conflict_sample():
    # Dual of a CNF with consecutive equalities and both incompatible endpoints.
    # Force first=1 and last=0, every assignment of the n inner bits is negative.
    # The BP checks the equalities individually. Dropping an inner query pair lets
    # an inconsistent path use 1 then 0 at that variable, and only there.
    tests=0
    for n in range(1,10):
        hyper=set()
        for internal in product(range(2), repeat=n-1):
            choices=(1,)+internal+(0,)
            # Equality at step j reads the same value for both endpoints.
            C=frozenset(j for j in range(n) if choices[j]!=choices[j+1])
            assert C
            hyper.add(C)
        assert all(frozenset([i]) in hyper for i in range(n))
        # A different deterministic BP can inspect the endpoints before the middle.
        tests+=len(hyper)
    return tests


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(orbits=orbits(), circuits=check_4(), elementary_hyperedges=conflict_sample()),
                     indent=2))
