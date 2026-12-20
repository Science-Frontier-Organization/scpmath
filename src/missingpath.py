"""H3. Dropping even one coordinate from every report can hide almost
all path exceptions. All population comparisons below are exact.
"""
from itertools import product
from collections import Counter
from fractions import Fraction as Q
from mediation import jumps,code

def parity(x):return sum(x)%2
def drop(X,j):
    return Counter(t[:j]+t[j+1:] for t in X)
def decode(z,w):
    cur=z;row=[]
    for v in w[:-1]:cur^=v;row.append(cur)
    assert code(z,tuple(row))==w
    return tuple(row)
def label(z):
    t=0
    for j,x in enumerate(z):
        if x:t^=j
    return t
def even(n):
    return [s for s in product((0,1),repeat=n) if not parity(s)]
def weave(B,A):
    return tuple(B[k//2] if k%2==0 else A[k//2] for k in range(len(A)+len(B)))
def paired(d):
    # A has the odd indices. B has the (possibly larger) even index set.
    b=(d+2)//2;a=d+1-b
    g=1<<(b.bit_length()-1)
    source=[];other=[];matched=badcost=0
    support=set()
    for A in even(a):
        for B in even(b):
            if label(B[:g]):continue
            x=decode(0,weave(B,A));support.add(x)
            for j in range(g):
                y=decode(1,weave(tuple(v^(k==j) for k,v in enumerate(B)),A))
                z=decode(1,weave(tuple(v^((k==j)^(k==0)) for k,v in enumerate(B)),
                                  tuple(v^(k==0) for k,v in enumerate(A))))
                assert not jumps(x,y) and len(jumps(x,z))==int(j!=0)
                source.append(y);other.append(z);matched+=not jumps(x,z)
                badcost+=len(jumps(x,z))
    N=2**(d-1)
    assert len(source)==len(other)==len(set(source))==len(set(other))==N
    assert set(source).isdisjoint(other)
    for j in range(d):assert drop(source,j)==drop(other,j)
    # Independently test the right-side neighborhood obstruction.
    reachable={tuple(v^(i<j) for i,v in enumerate(x))
            for x in support for j in range(d+1)}
    assert len(reachable&set(other))==matched==N//g
    assert badcost==N-matched
    return dict(d=d,group=b,labels=g,pop=N,exception=str(Q(N-matched,N)),
            matched=matched,extra=badcost)
def exact(d):
    # Exhaust ALL right-side subsets of one parity and compute the sharp
    # loss formula, independently of the balanced construction.
    N=1<<(d-1)
    y=[[i for i in range(1<<d) if i.bit_count()%2==j] for j in (0,1)]
    def neighbors(x):
        return sum(1<<(x^((1<<j)-1)) for j in range(d+1))
    D,E=[[neighbors(x) for x in X] for X in y]
    best=0;example=None
    for mask in range(1<<N):
        U=0
        for i,m in enumerate(E):
            if mask>>i&1:U|=m
        forced=sum(m&U==m for m in D)
        loss=mask.bit_count()-forced
        if loss>best:
            best=loss;example=(mask.bit_count(),forced)
    b=(d+2)//2
    assert best*b<=N*(b-1)
    if not b&(b-1):assert best*b==N*(b-1)
    return dict(d=d,delta=str(Q(best,N)),terms=1<<N,witness=example)

def barriers(groups,size):
    V=list(even(size))
    A=[];B=[];Y=[]
    for row in product(V,repeat=groups):
        x=tuple(y for block in row for y in (0,)+block)+(0,)
        y=tuple(1-v for v in x)
        z=tuple(v^(j%(size+1)==1) for j,v in enumerate(y))
        A.append(x);B.append(y);Y.append(z)
    k=len(A[0]);cuts=0
    for u,v,w in zip(A,B,Y):
        assert not jumps(u,v) and len(jumps(u,w))==groups
    assert min(len(jumps(u,v)) for u in A for v in Y)==groups
    if groups==1:
        for j in range(1,size+1):
            alt=[tuple(v^(i==j) for i,v in enumerate(y)) for y in B]
            assert Counter(alt)==Counter(Y) and drop(Y,j)==drop(B,j)
            assert all(jumps(u,v)==(j+2,) for u,v in zip(A,alt))
            cuts+=1
    return dict(length=k,groups=groups,internal=size,pop=len(A),
        minRestarts=groups,dispensableSeparately=cuts)
def fiber(d):
    a=list(product((0,1),repeat=d))
    evenY=[x for x in a if not parity(x)]
    oddY=[x for x in a if parity(x)]
    N=len(evenY)
    def support(t):
        return evenY*(3-t)+oddY*t
    data=[]
    # Compute the deficiency for a balanced cut using counts only.
    b=(d+2)//2;g=1<<(b.bit_length()-1)
    S=[x for x in oddY if label(code(1,x)[0::2][:g])]
    neigh={tuple(w^(i<j) for i,w in enumerate(x)) for x in S for j in range(d+1)}
    for t in range(4):
        Y=support(t)
        for j in range(d):assert drop(Y,j)==drop(support(0),j)
        # The old assignment always has label zero in its B group.
        p=[x for x in a if not label(code(0,x)[0::2][:g]) and parity(x)==0]
        assert not neigh.intersection(p)
        deficit=sum(x in set(S) for x in Y)
        assert deficit==t*(N-N//g)
        data.append(deficit)
    return dict(d=d,N=3*N,deficits=data)
def minimum(n):
    """Radius-one covers. A translate of any optimum contains 0."""
    size=1<<n
    balls=[tuple([i]+[i^(1<<j) for j in range(n)]) for i in range(size)]
    masks=[sum(1<<i for i in b) for b in balls]
    def fill(left,k):
        if not left:return ()
        if left.bit_count()>k*(n+1):return None
        for i in balls[(left&-left).bit_length()-1]:
            tail=fill(left&~masks[i],k-1)
            if tail is not None:return (i,)+tail
        return None
    for k in range(1,size+1):
        part=fill(((1<<size)-1)&~masks[0],k-1)
        if part is not None:return sorted((0,)+part)
    raise AssertionError('the cube covers itself')

def parity_lift(n,k,p):
    row=tuple((k>>j)&1 for j in range(n))
    return (parity(row)^p,)+row
def flip(row,i):
    return tuple(v^(i==j) for j,v in enumerate(row))
def cover_test(d):
    a=(d+1)//2;b=d+1-a;n=b-1
    C=minimum(n)
    cols={parity_lift(n,i,0) for i in C}
    cuts=set();left=set();pairs=[];Y=set();Z=set()
    for i in range(1<<n):
        v=parity_lift(n,i,1);w=flip(v,0)
        target=next(flip(v,j) for j in range(b) if flip(v,j) in cols)
        for u in even(a):
            x=decode(0,weave(target,u))
            y=decode(1,weave(v,u))
            z=decode(1,weave(w,flip(u,0)))
            assert not jumps(x,y)
            assert len(jumps(x,z))==int(w not in cols)
            if w not in cols:cuts.add(z)
            left.add(x);pairs.append((x,y,z));Y.add(y);Z.add(z)
    assert len(Y)==len(Z)==len(pairs)==1<<(d-1) and not Y&Z
    assert all(drop(Y,j)==drop(Z,j) for j in range(d))
    assert all(tuple(v^(i<j) for i,v in enumerate(x)) not in cuts
               for x in left for j in range(d+1))
    assert len(cuts)==(1<<(a-1))*((1<<n)-len(C))
    return dict(d=d,dimension=n,centers=C,delta=str(Q(len(cuts),len(Y))))
def slices(d):
    # Every pure neighbor x of y has a neighbor z in the opposite class
    # on y's own slice, changing one B coordinate.
    a=(d+1)//2;b=d+1-a
    count=0
    for y in even(d):
        G=code(1,y);v=G[::2];u=G[1::2]
        for k in range(d+1):
            X=flip(G,k)
            ok=False
            for j in range(b):
                # f sends B_j to A_(j mod a).
                H=weave(flip(v,j),flip(u,j%a))
                if sum(x!=w for x,w in zip(X,H))==1:
                    z=decode(1,H)
                    assert parity(z)==1 and not jumps(decode(0,X),z)
                    ok=True;break
            assert ok;count+=1
    return count

def audit():
    return dict(covers=[cover_test(d) for d in range(1,12)],
        slice_checks=sum(slices(i) for i in range(1,12)),
        balanced=[paired(i) for i in (*range(1,10),14,15)],
        fibers=[fiber(i) for i in range(2,9)],
        exhaustive=[exact(i) for i in range(1,6)],
        fixed=[barriers(1,i) for i in range(1,9)]
             +[barriers(i,3) for i in (2,3,4)])
if __name__=='__main__':print(audit())
