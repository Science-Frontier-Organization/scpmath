"""Finite checks for the homogeneous-segment protocol of C11.
A row is explicitly enumerated in these small examples. The coordinate
test assumes the no-false-collision event. The communication proof
charges a random short fingerprint, not an exact unbounded row name.
"""
from itertools import product
from functools import lru_cache
from collections import Counter
from random import Random
from dense import Table,dot,examples,served,stable

def moments(indices,values,D):
    return [sum(i**j*v for i,v in zip(indices,values)) for j in range(D)]

def undo(I,sums):
    # Invert the Vandermonde system by the corresponding polynomials.
    result=[]
    for a in I:
        term=[1];den=1
        for b in I:
            if b==a:continue
            term=[x-b*y for x,y in zip([0]+term,term+[0])]
            den*=a-b
        v=sum(x*y for x,y in zip(sums,term))
        assert v%den==0;result.append(v//den)
    return result

def capped(d):
    return Table({(x,0,y):tuple(min(d,i+int(x!=y)) for i in range(d+1))
                for x,y in product(range(2),repeat=2)})

def homogeneous(T,m):
    X=list(product(T.X,repeat=m));Y=list(product(T.Y,repeat=m))
    Mat=tuple(tuple(T.value(zip(x,[0]*m,y)) for y in Y) for x in X)
    H=frozenset(Mat[0])
    assert stable(H) and all(set(x)==H for x in Mat)
    return H,Mat
@lru_cache(None)
def wrap(l,v,r):return dot(dot(l,v),r)
def example(T,m,trials,seed):
    H,F=homogeneous(T,m)
    D=2*len(H)-1
    states=sorted(H);goals=list(product(states,repeat=2))
    good={(l,r):{v for v in states if l in served(H,v) or r in served(H,v)}
          for l,r in goals}
    # The lexicographically first representative is what all senders use.
    enc={};cand={}
    for lr in goals:
        l,r=lr
        rows=[tuple(wrap(l,v,r) for v in row) for row in F]
        enc[lr]=[rows.index(row) for row in rows]
        for j in range(len(F[0])):
            opts={}
            for i,row in enumerate(F):
                if row[j] not in good[lr]:continue
                assert opts.setdefault(row[j],enc[lr][i])==enc[lr][i]
            cand[lr,j]=set(opts.values())
    stat=Counter();rng=Random(seed);peak=0
    def one(U,V):
        nonlocal peak
        k=len(U);I=range(1,k+1)
        actual=[F[x][y] for x,y in zip(U,V)]
        alive=[set(states) for _ in range(k)]
        erased={}
        for lr in goals:
            l,r=lr
            # Encoder input is U alone.
            true=[enc[lr][u] for u in U]
            parity=moments(I,true,D)
            # This simulates exact equality to each listed candidate,
            # on the good fingerprint event. No prefix of U is supplied.
            keep=[t if t in cand[lr,y] else None for t,y in zip(true,V)]
            lost=[i for i,t in zip(I,keep) if t is None]
            erased[lr]=len(lost)
            for i in lost:alive[i-1].difference_update(good[lr])
            stat['unknown']+=len(lost)
            if 0<len(lost)<=D:
                known=moments(I,[v or 0 for v in keep],D)
                vals=undo(lost,[v-s for v,s in zip(parity,known)])
                for i,v in zip(lost,vals):keep[i-1]=v
                assert keep==true
                stat['restored']+=len(lost)
            if len(lost)>D:stat['skipped']+=1
            for i,(c,y) in enumerate(zip(keep,V)):
                if c is not None:
                    pred=wrap(l,F[c][y],r)
                    alive[i]={v for v in alive[i] if wrap(l,v,r)==pred}
        assert all(m in b for m,b in zip(actual,alive))
        stat['ambiguous']+=sum(len(b)>1 for b in alive)
        # Check every hybrid pair reachable by an arbitrary surviving suffix.
        for l in states:
            a=[l]
            for v in actual:a.append(dot(a[-1],v))
            for r in states:
                qset={r}
                for j in reversed(range(k)):
                    for b in qset:
                        n=erased[a[j],b];peak=max(peak,n)
                        assert n<=D
                        stat['cross']+=1
                    qset={dot(t,q) for t,q in product(alive[j],qset)}
                assert {dot(l,q) for q in qset}=={dot(a[-1],r)}
                stat['products']+=1
        stat['cases']+=1
    for _ in range(trials):
        k=rng.choice([D,D+1,3*D+1,7*D+2])
        U=[rng.randrange(len(F)) for _ in range(k)]
        if rng.randrange(2):
            V=list(U)
            for i in rng.sample(range(k),rng.randint(0,k)):
                V[i]=rng.randrange(len(F[0]))
        else:V=[rng.randrange(len(F[0])) for _ in range(k)]
        one(U,V)
    return dict(block=m,D=D,maxHybrid=peak,stats=dict(stat))

def audit():
    rows={}
    for i in range(1,5):rows['cap'+str(i)]=example(capped(i),i,130,101+i)
    for i,name in enumerate(['xor','equal']):
        rows[name]=example(examples()[name],3,200,201+i)
    return rows
if __name__=='__main__':print(audit())
