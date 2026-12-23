"""Af1-8, tests over actual trits, physical rows and cyclic shifts. Stdlib only."""
from math import comb
from random import Random
from itertools import product
from collections import Counter
import json

SEED=202612221926
R=Random(SEED)
V=list(product(range(3), repeat=2))
G=list(range(8))
ZERO=(0,0)
ONE=(1,0)
B=(0,1)


def plus(*vs):
    return tuple(sum(z)%3 for z in zip(*vs))


def mul(a,b):
    return ((a[0]*b[0]-a[1]*b[1])%3,(a[0]*b[1]+a[1]*b[0])%3)


U=[ONE]
for i in range(1,8):
    U.append(mul(U[-1],(1,1)))


def act(s,a):
    return mul(U[s%8],a)


def mat(A,x):
    return tuple((a*x[0]+b*x[1])%3 for a,b in A)


def val(row,a,b):
    return plus(mat(row[0],a),mat(row[1],b),row[2])


def label(x,i,j,c,d):
    def matrix(t,coeff):
        cols=[act(-x,(coeff*act(t,u)[0]%3,0)) for u in (ONE,B)]
        return tuple(zip(*cols))
    return matrix(i,c),matrix(j,d),act(-x,B)


def check_algebra():
    assert set(U)==set(V)-{ZERO}
    assert all(act(x,U[y])==U[(x+y)%8] for x,y in product(G,repeat=2))
    assert all((t,1) in U for t in range(3))
    count=0
    # Cache table values. Check all 8^6 x 9 left/right tuples including zero coefficients.
    for i,j,k,c,d in product(G,G,G,range(3),range(3)):
        r=label(k,i,j,c,d)
        assert val(r,act(-i,B),act(-j,B))==act(-k,B)
        for a,b in product(G,repeat=2):
            out=val(r,U[a],U[b])
            want=((c*U[(i+a)%8][0]+d*U[(j+b)%8][0])%3,1)
            assert act(k,out)==want
            # All 8 possibilities for the changed endpoint.
            assert out!=ZERO
            assert (U.index(out)+k)%8==U.index(want)
            count+=8
    for j in G:
        lam=(act(j,ONE)[0],act(j,B)[0])
        assert lam!=ZERO
        for y in G:
            assert sum(a*b for a,b in zip(lam,U[y]))%3==U[(j+y)%8][0]
    return count


def rank(rows):
    p={}
    for a in rows:
        while a:
            b=a.bit_length()
            if b not in p:
                p[b]=a
                break
            a^=p[b]
    return len(p)


def parity(n):
    return n.bit_count()&1


def lifted():
    for a,b in product(G,G):
        assert parity(sum(comb(a,t)*comb(t,b) for t in G)%2)==(a==b)
        for k in G:
            assert (comb((a+b)%8,k)-sum(comb(a,j)*comb(b,k-j) for j in range(k+1)))%2==0
    counts={}
    wrong_square=None
    for m in [1,2,3]:
        words=list(product(G,repeat=m))
        ix={z:i for i,z in enumerate(words)}
        N=len(words)
        plusrow=[[ix[tuple((a+b)%8 for a,b in zip(x,y))] for y in words] for x in words]
        def W(w):
            return [sum(1<<j for j,t in enumerate(row) if w>>t&1) for row in plusrow]
        data=range(1,256) if m==1 else (R.getrandbits(N) for _ in range(40 if m==2 else 6))
        cnt=0
        for w in data:
            if not parity(w):
                w^=1
            rows=W(w)
            assert rank(rows)==N
            if m==1 and wrong_square is None and any(parity(rows[i]&rows[j])!=(i==j)
                                                     for i in G for j in G):
                wrong_square=w
            cnt+=1
        counts[m]=cnt
    assert wrong_square is not None
    # Moment cancellation on free symbols using nontrivial product constraints.
    tested=0
    for t in (1,2,3):
        words=list(product(G,repeat=t))
        for drop in range(1,t+1):
            for k in range(10):
                f=[0]*len(words)
                # XOR of boxes with even support in >=drop separate factors.
                for _ in range(12):
                    mask=[R.randrange(1,256) for _ in range(t)]
                    for j in R.sample(range(t),drop):
                        mask[j]^=parity(mask[j])
                    for j,s in enumerate(words):
                        f[j]^=int(all(a>>b&1 for a,b in zip(mask,s)))
                # Transform independently over each tensor coordinate.
                coeff=f[:]
                for j in range(t):
                    stride=8**j
                    old=coeff
                    coeff=[]
                    for i in range(len(old)):
                        a=i//stride%8
                        coeff.append(sum(comb(a,b)*old[i+(b-a)*stride] for b in G)%2)
                assert all(sum(s)<=7*t-drop for s,a in zip(words,coeff) if a)
                assert all(f[i]==sum(coeff[j] for j in range(len(words)) if i&j==j)%2
                           for i in range(len(words)))
                tested+=1
    return dict(full_rank=counts, W_squared_not_identity_mask=wrong_square, moment_polynomials=tested)


def dnf(inst):
    vals=[{ZERO}]
    if not all(a[2] for a in inst[:-1]) or not inst[-1]:
        return False
    for i,j,rows in inst[:-1]:
        t={val(r,u,v) for u in vals[i] for v in vals[j] for r in rows}
        if len(t)>1:
            return True
        vals.append(t)
    u=next(iter(vals[-1]))
    return any(sum(a*b for a,b in zip(u,q))%3!=c for q,c in inst[-1])


def brute(inst):
    if not all(a[2] for a in inst[:-1]) or not inst[-1]:
        return False
    for vs in product(V,repeat=len(inst)-1):
        xs=(ZERO,)+vs
        if not all(sum(a*b for a,b in zip(xs[-1],q))%3==c for q,c in inst[-1]):
            continue
        if all(xs[k]==val(r,xs[i],xs[j]) for k,(i,j,rows) in enumerate(inst[:-1],1) for r in rows):
            return False
    return True


def triangular(inst):
    if not all(a[2] for a in inst[:-1]) or not inst[-1]:
        return False
    sz=2*(len(inst)-1)+1
    T=[[0]*sz for _ in range(sz)]
    T[0][0]=1
    for k,(i,j,rows) in enumerate(inst[:-1],1):
        A,D,a=rows[0]
        for e in range(2):
            r=T[2*k-1+e]
            r[0]=a[e]
            for ix,H in ((i,A),(j,D)):
                if ix:
                    for u in range(2):
                        r[2*ix-1+u]+=H[e][u]
    p=1
    while p<len(inst)-1:
        T=[[sum(a*b for a,b in zip(row,col))%3 for col in zip(*T)] for row in T]
        p*=2
    sol=[ZERO]+[(T[h][0],T[h+1][0]) for h in range(1,sz,2)]
    return (any(sol[k]!=val(r,sol[i],sol[j]) for k,(i,j,rows) in enumerate(inst[:-1],1)
                for r in rows) or
            any(sum(a*b for a,b in zip(sol[-1],q))%3!=c for q,c in inst[-1]))


def cases():
    counts=Counter()
    repeated=0
    def randmatrix():
        return tuple(R.choices(V,k=2))
    for n in (1,2,3,4):
        for _ in range(320):
            cells=[]
            witness=[ZERO]+R.choices(V,k=n)
            for v in range(1,n+1):
                i,j=R.choices(range(v),k=2)
                repeated+=i==j!=0
                rows=[]
                for _ in range(R.choice([0,1,1,2,3,4])):
                    A,C=randmatrix(),randmatrix()
                    a=tuple((x-y)%3 for x,y in zip(witness[v],plus(mat(A,witness[i]),mat(C,witness[j]))))
                    rows.append((A,C,R.choice([a,a,a,R.choice(V)])))
                cells.append((i,j,rows))
            t=[]
            for _ in range(R.randrange(5)):
                q=R.choice(V[1:])
                t.append((q,R.choice([R.randrange(3),sum(a*b for a,b in zip(q,witness[-1]))%3])))
            inst=cells+[t]
            u=brute(inst)
            assert u==dnf(inst)==triangular(inst)
            counts[n,u]+=1
    return dict(total=sum(counts.values()), classes={str(k):v for k,v in sorted(counts.items())},
                repeated_nonzero=repeated)


if __name__=="__main__":
    assert __debug__
    print(json.dumps(dict(seed=SEED, trit_pairs=check_algebra(),rank=lifted(),
                          all_input_checks=cases()),indent=2))
