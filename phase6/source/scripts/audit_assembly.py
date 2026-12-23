"""A2. Symbolic row ranges at the real constants and full tiny table scans."""
import json
from random import Random

SEED=202612222026
rng=Random(SEED)
J=16640
R=J//2
C=512*J


def physical(d):
    """Here all links are complete. Arrays denote disjoint ranges, not sampled matrices."""
    slots=[]
    links=[]

    def visit(h):
        I=len(slots)
        slots.extend([(h,"in")]* (256<<h))
        if h:
            l,m=visit(h-1)
            r,n=visit(h-1)
        O=len(slots)
        slots.extend([(h,"out")]* (256<<h))
        if not h:
            links.append((I,256,O,256,0))
        else:
            a=256<<(h-1)
            links.extend([(I,2*a,l,a,0),(I,2*a,r,a,0),(I,2*a,O,2*a,0),
                          (m,a,r,a,R),(n,a,O,2*a,R)])
        return I,O

    visit(d)
    assert len(slots)==512*(d+1)*(1<<d)
    reserved=set()
    routes=0
    tested=0
    for a,w,b,u,k in links:
        # A single row (0,1,...,512h-1,0,...,0) works on each scale.
        assert 0<w<=R and a+w<=b and b+u<=len(slots)
        for q in range(b,b+u):
            assert (q,k) not in reserved
            reserved.add((q,k))
            assert k+w<=J
            # All source indices in the whole interval are earlier than the first slot.
            assert J*(a+w)<=q*J+k
            routes+=w
            for j in [0,w-1,rng.randrange(w)]:
                i=q*J+k+j
                back=min(J*(a+j+1),i)
                assert back==J*(a+j+1)<=i
                assert i//J==q and (i+1-1)//J==q
                assert i+1<=(q+1)*J
                tested+=1
    assert len(reserved)==sum(u for _,_,_,u,_ in links)
    return dict(height=d,ports=len(slots),blocks=(2<<d)-1,interior_names=len(slots)*J,
                links=len(links),required_routes=routes,spot_checks=tested)


def tiny():
    scanned=0
    removed=0
    for m in range(0,17):
        for stride in [1,2,4,7]:
            n=m*stride
            # Include illegal future suggestions so that the clipping branch is tested.
            ptr=[min(i,stride*(rng.randrange(m+3)+1)) for i in range(n+1)]
            rows={(i,j):i+1 if i<=n and ptr[i]==j else 0
                  for i in range(n+2) for j in range(n+2)}
            scanned+=len(rows)
            nonzero=[(x,y,z) for (x,y),z in rows.items() if z]
            assert len(nonzero)==n+1 and sorted(z for _,_,z in nonzero)==list(range(1,n+2))
            for ban in range(n+2):
                st={0}
                old=-1
                while len(st)!=old:
                    old=len(st)
                    for x,y,z in nonzero[::-1]:
                        if x in st and y in st and z!=ban:
                            st.add(z)
                assert st==set(range(ban if ban else n+2))
                removed+=int(bool(ban))
    return dict(scanned_cells=scanned,deleted_unique_producers=removed)


def logs():
    rounds=0
    L=lambda n:n.bit_length()-1
    for c in [1,2,3,4,7,11,31]:
        D=1<<(64*c)
        F=c+D*c+4*D
        for d in [L(F)+1,L(F)+2,L(F)+10,2*L(F)+4]:
            low=F*(d+1)*(1<<d)
            high=F*(d+2)*(2<<d)
            for h in [low,low+1,high-1,rng.randrange(low,high)]:
                n=c*(d+1)*(1<<d)
                assert n<=h and D*n<=h-n and 4*D*(d+1)*(1<<d)<=h-n
                assert d<=L(h)<3*(d+1) and L(L(h))<=3*L(d+1)
                state=L(d+1)*(1<<d)
                assert h*L(L(h))<=12*F*(L(h)+1)*state
                assert (h+2)*L(L(h+2))<=96*F*L(h+2)*state
                rounds+=1
    return rounds


if __name__=="__main__":
    print(json.dumps(dict(seed=SEED,J=J,C=C,full_width=[physical(h) for h in range(5)],
                          tiny=tiny(),arithmetic_cases=logs()),indent=2))
