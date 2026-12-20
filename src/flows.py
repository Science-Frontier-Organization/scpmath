"""Sharp partial identification of an interpretation change outside the
newly blocked group. Coupling checks enumerate integer-type populations."""
from itertools import product,combinations_with_replacement
from collections import defaultdict
from gating import table
# Response means ordered Y00,Y10,Y01,Y11. Types U,V ordered 00,10,01,11.
def masses(p):
    z,b,a,r=p
    return z,b-z,a-z,r-a-b+z
def means(m):
    a,b,c,d=m
    return a,a+b,a+c,a+b+c+d
def interval(x,y):
    A,B,C,D=x
    a1,b1,c1,d1=y
    if min(*x,*y)<0 or sum(x)!=sum(y):return None
    a=A-a1;b=B-b1;c=c1-C
    lo=max(0,-b)+max(0,-c)
    hi=min(a-c,b1+C)
    if lo>hi:return None
    return lo,hi

def construct(x,y,w):
    A,B,C,D=x
    a1,b1,c1,d1=y
    a=A-a1;b=B-b1;c=c1-C
    p=max(0,-b,w-C);q=w-p
    M=[[a1,p,c+q,a-p-c-q],[0,b1-p,0,b+p],[0,0,C-q,q],[0,0,0,D]]
    assert min(z for row in M for z in row)>=0
    assert tuple(map(sum,M))==x
    assert tuple(map(sum,zip(*M)))==y
    return M

def audit():
    types=[(i,j) for i,j in product(range(4),repeat=2) if (i&j)==i]
    assert len(types)==9
    n=6
    truth=defaultdict(set)
    total=0
    for r in range(n+1):
        for t in combinations_with_replacement(types,r):
            x=tuple(sum(i==z for i,j in t) for z in range(4))
            y=tuple(sum(j==z for i,j in t) for z in range(4))
            w=sum((i,j) in ((0,1),(2,3)) for i,j in t)
            truth[x,y].add(w)
    allm=[x for x in product(range(n+1),repeat=4) if sum(x)<=n]
    positiveAndSpill=0
    for x,y in product(allm,repeat=2):
        if sum(x)!=sum(y):continue
        got=interval(x,y);total+=1
        if got is None:
            assert (x,y) not in truth
            continue
        l,h=got
        assert set(range(l,h+1))==truth[x,y]
        assert masses(means(x))==x
        if l>0 and y[2]-x[2]+x[1]-y[1]>0:positiveAndSpill+=1
        for w in range(l,h+1):construct(x,y,w)
    data={}
    for name in ('reference','meaning_changes','text_also_opens','willingness_changes','selected_reversal','hidden_spill'):
        if name=='hidden_spill':
            x,y=(40,20,10,10),(15,25,25,15)
        else:
            ans=table(name)
            x=masses(ans['s0']['y']);y=masses(ans['s1']['y'])
        got=interval(x,y)
        data[name]=dict(types=[x,y],potentialMeans=[means(x),means(y)],range=got)
        if got:
            l,h=got
            data[name].update(extremalTransfers=[construct(x,y,w) for w in got],
                              gap=(y[2]-x[2]+x[1]-y[1]))
    return dict(n=n,tablePairs=total,feasible=len(truth),positiveButForcedOutside=positiveAndSpill,
                cases=data)
if __name__=='__main__':
    d=audit()
    print(d['tablePairs'],d['feasible'],d['positiveButForcedOutside'])
    for key,v in d['cases'].items():print(key,v['types'],v['range'])
