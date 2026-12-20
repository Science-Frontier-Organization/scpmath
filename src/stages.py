"""E13. Acyclic controllers at nested tail targets. Tests both orders of
uniformization: apply to physical kernels vs only to a restricted subproblem.
All policies in the upper bound run on the original, non-uniformized machine.
"""
from adaptive import Model
from layers import Support,ladder
from deadline import uniform
from random import Random
from fractions import Fraction as F
from itertools import product

def slopes(j,b):
    # B = L**alpha, beta=b.  h_0=L, h_{r+1}=(h_r/B)**b.
    b=F(b);a=1/sum(b**-r for r in range(j))
    y=[F(1)]
    for _ in range(j):y.append(b*(y[-1]-a))
    assert y[-1]==0 and y[-2]==a
    return y

class Joint:
    def __init__(self,m):
        self.actual=Support(m);self.fake=Support(uniform(m));self.cache={}
        self.ids=self.actual.ids
        assert self.ids==self.fake.ids
    def layer(self,z,unif):
        key=(z,unif)
        if key in self.cache:return self.cache[key]
        e=self.fake if unif else self.actual
        if z is None:
            g=e.M.analyze()[0]
            v={i for i,(q,T) in enumerate(e.ids) if q in g[T]}
        else:
            v=e.step(z)
            assert e.Z<=v<=z
            if unif:
                u=self.actual
                B=Model(u.M.m,u.M.D,[u.safe(i,z) if i in z else [] for i in range(len(u.ids))],
                        [[2**u.M.m-1] if i in u.Z else [] for i in range(len(u.ids))])
                g=uniform(B).analyze()[0]
                assert v=={i for i in z if i in g[u.ids[i][1]]}
        self.cache[key]=frozenset(v)
        return self.cache[key]
    def all(self,j):
        layers=[]
        for p in range(j+1):
            z=None;seq=[]
            for r in range(j):
                z=self.layer(z,r<p)
                seq.append(z)
            if p:assert all(a<=b for a,b in zip(seq,layers[-1]))
            layers.append(seq)
        return layers
    def positions(self,j):
        z=self.all(j)
        return [max((p for p,seq in enumerate(z) if t in seq[-1]),default=-1)
                for t in range(len(self.ids))]

def machine(j,p):
    # Full support state includes all three worlds, encoded by mask 7.
    # Return the index of the initial physical state as well as the machine.
    assert 0<=p<j
    A=[]
    def build():
        i=len(A);A.append([]);return i
    def wait(i,S):
        r=[(i,tuple(2*int(k==w) for k in range(3))) for w in sorted(S)]
        r.append((i,tuple(2 if k in S else 4 for k in range(3))))
        A[i].append(r)
    def move(i,q):
        A[i].append([(q,(4,)*3)])
    def branch(w):
        last=None
        for k in range(p):
            i=build()
            wait(i,{w,2} if (p-1-k)%2==0 else {1-w,2})
            if last is not None:move(i,last)
            last=i
        return last
    a,b=branch(0),branch(1)
    z=build();wait(z,{2})
    A[z].append([(z,(1,3,2)),(z,(3,1,2))])
    if p:
        move(z,a);move(z,b)
    for k in range(j-1-p):
        i=build();wait(i,{0,1} if k%2==0 else {2})
        move(i,z);z=i
    return Model(3,4,A,[[1,2,4] for _ in A]),z

def sharp(j,p):
    if p==j:
        m,start=ladder(j),j-1
    else:
        m,start=machine(j,p)
    C=Joint(m);idx=C.ids.index((start,2**m.m-1))
    a=C.positions(j)[idx];b=C.positions(j+1)[idx]
    assert (a,b)==(p,-1),(j,p,a,b)
    return dict(j=j,p=p,states=m.n,worlds=m.m,top=a,
                exponents={str(t):str(max(F(1),2*slopes(j,t)[p])) for t in [1,2,3,5,20]})

def audit():
    examples=[sharp(j,p) for j in range(1,8) for p in range(j+1)]
    rng=Random(66462);tot=checks=0;table={}
    for k,n in product((2,3),(1,2,3)):
        for i in range(35):
            A=[]
            for _ in range(n):
                row=[]
                for _ in range(2):
                    t=tuple(rng.randrange(5) for _ in range(k))
                    row.append([(rng.randrange(n),t),(rng.randrange(n),tuple(4-v for v in t))])
                A.append(row)
            answer=[[1<<i for i in range(k)] if i%2 else
               [rng.randrange(2**k) for _ in range(k)] for q in range(n)]
            C=Joint(Model(k,4,A,answer));grade=C.actual.classify();tot+=1
            for j in range(1,n+2):
                v=C.positions(j)
                for pt,x in zip(C.ids,v):
                    g=grade[pt]
                    ok=(g in ('almost','bounded') or type(g)==int and g>=j)
                    assert (x>=0)==ok
                    if g in ('almost','bounded'):assert x==j
                    key=f'{j},{x}';table[key]=table.get(key,0)+1;checks+=1
    assert slopes(2,2)==[F(1),F(2,3),0]
    return dict(examples=examples,randomMachines=tot,randomTests=checks,
                frequenciesByLengthAndUniformPrefix=table)

if __name__=='__main__':print(audit())
