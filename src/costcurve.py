"""F6b: exact water level on square costs. Test against all cut subsets
and the feasibility of the resulting null model. All widths in mean units.
A None price denotes permanent exclusion. Inputs h_i are sqrt(prices).
"""
from fractions import Fraction as R
from itertools import combinations,product
from random import Random
from math import log, ceil
from zigzag import extremal
from trialcost import certificate

def volume(d,h,t):
    return sum(v if p is None else min(v,p*t) for v,p in zip(d,h))

def level(d,h,G):
    assert len(d)==len(h) and G>0 and all(0<=v<=G for v in d)
    assert all(b is None or b>0 for b in h)
    if sum(d)<G:return 'archive',None
    residual=G-sum(v for v,b in zip(d,h) if b is None)
    if residual<=0:return 'impossible',R(0)
    active=sorted((v/b,v,b) for v,b in zip(d,h) if b is not None)
    H=sum(b for _,_,b in active)
    for cut,v,b in active:
        if residual<=cut*H:
            t=residual/H
            assert volume(d,h,t)==G and volume(d,h,t/2)<G
            return 'sample',t
        residual-=v;H-=b
    raise AssertionError('no root')
def exhaustive(d,h,G):
    a=[]
    allowed=[i for i,b in enumerate(h) if b is not None]
    for k in range(1,len(allowed)+1):
        for J in combinations(allowed,k):
            need=G-sum(v for i,v in enumerate(d) if i not in J)
            a.append(need/sum(h[i] for i in J))
    return max([0]+a)
def trial(d,h,G,alpha=0.05,oracle=True):
    mode,t=level(d,h,G)
    record=dict(d=list(map(str,d)),rootCost=h,gap=str(G),status=mode)
    if mode=='archive':
        assert sum(d)<G
        return record
    if oracle:assert t==exhaustive(d,h,G)
    r=len(d)//2-1
    a,E,P,Q=extremal(r)
    if mode=='impossible':
        x=G;delta=[]
        for v,b in zip(d,h):
            q=0 if b else min(x,v)
            delta.append(q);x-=q
        certificate(a,E,P,Q,delta,G)
        return dict(record,perturbation=list(map(str,delta)))
    active=[i for i,b in enumerate(h) if b and t*b<=d[i]]
    delta=[v if b is None else min(v,t*b) for v,b in zip(d,h)]
    certificate(a,E,P,Q,delta,G)
    assert sum(delta)==G
    H=sum(h[i] for i in active)
    e=t*H
    assert e==G-sum(v for i,v in enumerate(d) if i not in active) and e>0
    n=[ceil(2*H*log(1/alpha)/(e*e*b)) if i in active else 0 for i,b in enumerate(h)]
    budget=sum((b*b if b else 0)*k for b,k in zip(h,n))
    assert sum(1/u for u in n if u)<=float(e*e)/(2*log(1/alpha))+1e-14
    assert 0<float(t*t*budget)<=2*log(1/alpha)+float(G*G)+1.e-10
    return dict(record,level=str(t),active=active,perturbation=list(map(str,delta)),
                draws=n,guaranteedBudget=budget,relativeCost=str(1/t**2),residual=str(e))

def assigned(h,edges,choice):
    b=list(h)
    for row,i in zip(edges,choice):
        if i is not None:b[i]=row[i] if b[i] is None else min(row[i],b[i])
    return b

def matching(d,h,edges,t):
    # DP over used vertices. Improvements are separable on a matching.
    start=volume(d,h,t)
    base=[v if b is None else min(v,b*t) for v,b in zip(d,h)]
    val={0:(R(0),[])}
    for row in edges:
        nxt={}
        for used,(V,sel) in val.items():
            for i in [None,*sorted(row)]:
                if i is not None and used>>i&1:continue
                s=used if i is None else used|(1<<i)
                v=V+(0 if i is None else max(0,base[i]-t*row[i]))
                if s not in nxt or v>nxt[s][0]:nxt[s]=(v,sel+[i])
        val=nxt
    cost,sel=max(val.values(),key=lambda w:w[0])
    new=assigned(h,edges,sel)
    assert start-cost==volume(d,new,t)
    return start-cost,sel
def brute(d,h,edges,t):
    return min(volume(d,assigned(h,edges,c),t)
               for c in product(*[[None,*e] for e in edges])
               if len([i for i in c if i is not None])==len(set(c)-{None}))
def audit():
    rng=Random(20261220)
    cnt={'sample':0,'impossible':0,'archive':0};pairs=0
    for k in range(900):
        m=2*rng.randrange(2,6);G=R(1,8)
        d=[R(rng.randrange(2+k%8),64) for i in range(m)]
        h=[rng.choice([1,2,3,4,6,None]) for i in range(m)]
        result=trial(d,h,G);cnt[result['status']]+=1
        if k<225:
            edges=[{i:rng.randrange(1,5) for i in range(m) if rng.randrange(3)==0}
                   for _ in range(1+k%4)]
            for t in [R(0),R(1,512),R(1,128),R(1,32)]:
                assert matching(d,h,edges,t)[0]==brute(d,h,edges,t)
                pairs+=1
    ex=[];G=R(1,8);d=[R(v,64) for v in [4,3,8,0,2,8]]
    for b in [[None,2,None,4,3,2],[None,2,3,4,3,2],[1,2,3,4,3,2]]:
        ex.append(trial(d,b,G))
    ex.append(trial([R(i,64) for i in (2,1,1,0,2,1)],b,G))
    edges=[{0:1,2:2},{2:1,3:2,5:1}]
    h=[None,2,None,4,3,2]
    z=[]
    for j in range(3):
        sel=matching(d,h,edges[:j],R(1,128))
        z.append(dict(volume=str(sel[0]),assigned=sel[1],
                      game=trial(d,assigned(h,edges[:j],sel[1]),G)))
    return dict(random=cnt,allocationChecks=pairs,examples=ex,
                matchingExample=dict(slots=edges,probe='1/128',best=z))
if __name__=='__main__':print(audit())
