"""A single paid release followed by endogenous observations. No external solver.
The exact optimum is certified by a matching and Hall cuts valid for EVERY
capacity vector, not merely by testing a particular probing strategy.
"""
from itertools import product
from math import log2,ceil
from collections import defaultdict,Counter,deque
from fractions import Fraction as F
from pathlib import Path
import json

def step(state,value,kind):
    if kind=='echo':return int(value) or None
    if kind=='instant':return None
    if kind=='pair':
        return 0 if int(value) else (1 if state==0 else None)
    if kind=='twozeros':
        return state if int(value) else (1 if state==0 else None)
    assert kind=='core'
    x=min(100,state+15) if int(value) else max(20,state-20)
    return x if x>=45 else None

def trace(x,t,kind='core'):
    s=35 if kind=='core' else 0
    for i in range(t,len(x)):
        s=step(s,x[i],kind)
        if s is None:return x[t:i+1]
    return x[t:]

def stream(x,arm):
    w={'earlyAck':50,'earlyIgnore':20}.get(arm,35)
    z='';states=[]
    for j,c in enumerate(x,1):
        allowed=w>=45 or arm=='all' or arm=='only'+str(j)
        if allowed:
            w=min(100,w+15) if c=='1' else max(20,w-20)
            z+=c
        else:z+='.'
        states.append(w)
    return z,states

def offline_labels():
    path=Path(__file__).resolve().parents[1]/'data'/'labels.json'
    data=json.loads(path.read_text(encoding='utf8'))
    assert data['m']==5 and data['worlds']==len(data['records'])==288
    maps=defaultdict(dict)
    for r in data['records']:
        x,arm=r['bits'],r['arm']
        assert x not in maps[arm]
        z,states=stream(x,arm)
        assert z==r['z'] and states==[y['w'] for y in r['seq']]
        if arm.startswith('only'):
            j=int(arm[4:])-1
            assert z.replace('.','')==trace(x,j)
        maps[arm][x]=z
    ans={}
    for arm,table in maps.items():
        assert len(table)==32
        out=Counter(table.values())
        # All unseen coordinates vary freely, as initial eligibility and
        # subsequent decisions are determined by previous observations.
        assert all(v==1<<z.count('.') for z,v in out.items())
        gap=sum(v*int(log2(v)) for v in out.values())/32
        ans[arm]=dict(outcomes=len(out),worstBits=(max(out.values())-1).bit_length(),
                      entropyRemaining=gap,expectedReplies=5-gap,fibreSizes=out)
    return ans

def truth(n,kind):
    words=[''.join(t) for t in product('01',repeat=n)]
    table=[[trace(x,j,kind) for j in range(n)] for x in words]
    return words,table

def matching(tab,cap):
    n=len(cap)
    holders=defaultdict(set)
    choices={}
    for root in range(len(tab)):
        q=deque([root]);seen={root};prev={};goal=None
        while q and goal is None:
            x=q.popleft()
            for j,y in enumerate(tab[x]):
                edge=j,y
                if edge in prev:continue
                prev[edge]=x
                if len(holders[edge])<cap[j]:
                    goal=edge;break
                for nx in sorted(holders[edge]):
                    if nx not in seen:
                        seen.add(nx);q.append(nx)
        if goal is None:
            vals=tuple(len({tab[x][j] for x in seen}) for j in range(n))
            assert sum(c*a for c,a in zip(cap,vals))<len(seen)
            return None,(vals,tuple(sorted(seen)))
        edge=goal
        while edge is not None:
            x=prev[edge]
            old=choices.get(x)
            if old is not None:holders[old].remove(x)
            holders[edge].add(x)
            choices[x]=edge
            edge=old
    return choices,None

def possible(k,n,cuts):
    # Enumerate allocations of k messages to n starts, pruning by valid cuts.
    # Most mass on an early start is tried first. All unvisited positions
    # are bounded by the best possible coefficient in each inequality.
    def rec(j,left,prefix,rhs):
        for a,b in zip(cuts,rhs):
            if left*max(a[j:])<b:return
        if j==n-1:
            yield tuple(prefix+[left]);return
        for v in range(left,-1,-1):
            rest=[b-a[j]*v for b,a in zip(rhs,cuts)]
            yield from rec(j+1,left-v,prefix+[v],rest)
    yield from rec(0,k,[],[len(t) for t in cuts.values()])

def solve(n,kind):
    words,tab=truth(n,kind)
    def newcut(ids):
        return tuple(len({tab[i][j] for i in ids}) for j in range(n))
    C={}
    for ids in [tuple(range(len(tab)))]+[tuple(i for i,x in enumerate(words) if x[:k]=='0'*k) for k in range(1,n+1)]:
        C.setdefault(newcut(ids),ids)
    k=1;tries=0
    while True:
        cap=next(possible(k,n,C),None)
        if cap is None:k+=1;continue
        choices,cut=matching(tab,cap)
        tries+=1
        if cut is None:break
        co,ids=cut
        assert len(ids)>len(C.get(co,()))
        C[co]=ids
    fixed=min(max(Counter(t).values()) for t in zip(*tab))
    row=dict(n=n,kind=kind,messages=k,bits=(k-1).bit_length(),bestFixed=fixed,
             vector=cap,calls=tries,hallCuts=[dict(co=a,ids=ids) for a,ids in C.items()])
    # Decoder sees start+copy in the message, and the response.
    decode={};code=[]
    h=Counter()
    for i,x in enumerate(words):
        j,y=choices[i]
        copy=h[j,y];h[j,y]+=1
        assert copy<cap[j]
        key=sum(cap[:j])+copy
        assert (key,y) not in decode
        decode[key,y]=x
        code.append(key)
    row['wordToMessage']=code
    verify(row)
    return row

def verify(cert):
    n=cert['n'];k=cert['messages']
    words,tab=truth(n,cert['kind'])
    C={}
    for cut in cert['hallCuts']:
        S=cut['ids']
        assert S and len(set(S))==len(S) and 0<=min(S)<=max(S)<len(tab)
        a=tuple(len({tab[i][j] for i in S}) for j in range(n))
        assert a==tuple(cut['co'])
        C[a]=S
    assert next(possible(k-1,n,C),None) is None
    where=[j for j,w in enumerate(cert['vector']) for _ in range(w)]
    assert len(where)==k
    code=cert['wordToMessage']
    assert len(code)==len(words) and min(code)>=0 and max(code)<k
    assert len({(v,tab[i][where[v]]) for i,v in enumerate(code)})==1<<n
    return True

def spectral():
    states=tuple(range(45,101,5))
    e=[[states.index(y) for b in (0,1) if (y:=step(x,b,'core')) is not None] for x in states]
    from35=[step(35,b,'core') for b in (0,1)]
    assert from35==[None,50]
    def mv(v):return tuple(sum(v[j] for j in row) for row in e)
    primitive=[]
    for i in range(12):
        v=tuple(int(j==i) for j in range(12))
        for _ in range(12):v=mv(v)
        primitive.append(min(v))
    assert min(primitive)>=1
    v=(1,)*12
    for _ in range(512):v=mv(v)
    z=[F(x,y) for x,y in zip(mv(v),v)]
    assert F(1781423859617,10**12)<min(z)<=max(z)<F(1781423859618,10**12)
    mid=float((max(z)+min(z))/2);a=log2(mid)
    return dict(states=states,edges=e,power12Minimum=min(primitive),
        rigorousBounds=['1.781423859617','1.781423859618'],lambdaEstimate=round(mid,12),
        savingsCoefficient=round(a/(1-a),9))

def growth(n,kind):
    v={35 if kind=='core' else 0:1}
    surv=[1]
    for j in range(n):
        z=Counter()
        for x,w in v.items():
            for c in ('0','1'):
                y=step(x,c,kind)
                if y is not None:z[y]+=w
        v=z
        surv.append(sum(v.values()))
    return surv

def audit():
    ans=[]
    for kind,m in [('core',7),('echo',7),('instant',5),('pair',7),('twozeros',6)]:
        a=growth(9,kind)
        for n in range(1,m+1):
            row=solve(n,kind);ans.append(row)
            if kind=='instant':assert row['bits']==n-1
            if kind=='echo':assert a[n]==1
            if kind=='twozeros':assert a[n]==n+1
            words,t=truth(n,kind)
            assert len(set(row[0] for row in t))==1+sum(a[:n])
    return dict(realInterface=offline_labels(),spectral=spectral(),exact=ans,
        survival={s:growth(40,s) for s in ('core','echo','instant','pair','twozeros')})

if __name__=='__main__':
    r=audit()
    print(r['spectral'])
    for p in r['exact']:print(p['kind'],p['n'],p['messages'],p['bestFixed'],p['vector'],p['calls'],flush=True)
