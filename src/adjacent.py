"""H2. Adjacent binary records under randomized source assignment.
Counts use a common denominator N. Lists of bounds include the two
endpoints. Every other feasible count has the same parity.
"""
from itertools import product,permutations,combinations_with_replacement

def interval(a,b,n):
    return abs(a-b),min(a+b,2*n-a-b)
def indices(x):return range(x[0],x[1]+1,2)
def merge(x,y):
    L,U=max(x[0],y[0]),min(x[1],y[1])
    assert not (x[0]-y[0])%2
    return None if L>U else (L,U)
def propagate(bounds,loss):
    # Return the tight projections for each stage or None if infeasible.
    f=[bounds[0]]
    for (a,b),(l,u) in zip(bounds[1:],loss):
        p=merge((a,b),(f[-1][0]-u,f[-1][1]-l))
        if p is None:return
        f.append(p)
    for i in range(len(loss)-1,-1,-1):
        l,u=loss[i]
        f[i]=merge(f[i],(f[i+1][0]+l,f[i+1][1]+u))
        assert f[i] is not None
    return f

def canonical(A):
    return tuple(sum(x for x in row) for row in zip(*A))
def project(A):
    a=canonical(A)
    return a,tuple(sum(x[i]!=x[i+1] for x in A) for i in range(len(a)-1))
def contract(A,B):
    a,aa=project(A);b,bb=project(B);n=len(A)
    return [interval(u,v,n) for u,v in zip(a,b)],[interval(u,v,n) for u,v in zip(aa,bb)]

def direct_local(A,B):
    RECS=[]
    def f(u):return u[0],u[1],u[0]^u[1]
    X=tuple(f(u) for u in A)
    for C in set(permutations(B)):
        Y=tuple(f(u) for u in C)
        RECS.append(tuple(sum(x!=y for x,y in zip(s,t)) for s,t in zip(zip(*X),zip(*Y))))
    return set(RECS)

def local():
    checks=triples=0
    for n in range(1,6):
        Z=list(combinations_with_replacement(product(range(2),repeat=2),n))
        for A,B in product(Z,repeat=2):
            bounds,loss=contract(A,B)
            predicted={s for s in product(*(indices(t) for t in bounds+loss))
                        if 2*max(s)<=sum(s)<=2*n}
            data=direct_local(A,B)
            assert data==predicted
            pure=[(u,v) for u,v,w in predicted if u-v==w]
            profiles=propagate(bounds,loss)
            actual=[(min(x),max(x)) for x in zip(*pure)] if pure else None
            assert actual==profiles
            triples+=len(predicted);checks+=1
    return [checks,triples]

def enumerate_chain(n,d):
    # Enumerate every pure paired path and all populations of size n.
    # Project away all higher-order associations. Compare the full
    # joint profile set, not just one minimum at a time.
    X=list(product((0,1),repeat=d))
    single=[(x,tuple(z^int(i<j) for i,z in enumerate(x))) for x in X for j in range(d+1)]
    seen={}
    for pop in combinations_with_replacement(single,n):
        A,B=zip(*pop)
        phi=tuple(sum(x[i]!=y[i] for x,y in pop) for i in range(d))
        seen.setdefault((project(A),project(B)),set()).add(phi)
    alltab={}
    for A in combinations_with_replacement(X,n):
        alltab.setdefault(project(A),A)
    possible=0
    for (a,A),(b,B) in product(alltab.items(),repeat=2):
        bounds,loss=contract(A,B)
        actual=seen.get((a,b),set())
        pred={u for u in product(*(indices(t) for t in bounds))
                 if all(L<=x-y<=U for x,y,(L,U) in zip(u,u[1:],loss))}
        assert actual==pred
        proj=propagate(bounds,loss)
        assert proj==([(min(x),max(x)) for x in zip(*actual)] if actual else None)
        possible+=len(pred)
    return dict(n=n,d=d,tables=len(alltab)**2,pure=len(seen),profiles=possible)
def long_chain(m):
    # Fair stages. Each reported edge consumes 1/(m-1) of influence.
    n=2*(m-1)
    b=[(0,n)]*(m+1)
    limits=[(2,2)]*m
    assert propagate(b,limits) is None
    for i in range(m):
        p=propagate(b,limits[:i]+[(0,n)]+limits[i+1:])
        assert p is not None
    return dict(edges=m,N=n,dropAnyPass=m)

def audit():
    return dict(local=local(),exhaustive=[enumerate_chain(n,d)
        for n,d in [(1,3),(2,3),(2,4),(3,3)]],
        longWitness=[long_chain(m) for m in [2,3,5,17,100]])
if __name__=='__main__':print(audit())
