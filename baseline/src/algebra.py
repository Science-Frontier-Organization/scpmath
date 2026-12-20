"""Scalar reference, using integers only. Independent of Node and the previous work."""
from itertools import product,combinations,accumulate
from collections import Counter,deque,defaultdict
from fractions import Fraction as F
from functools import reduce
from math import ceil,log2

G=tuple(range(20,101,5))
D={'+':15,'-':-20,'0':0,'r':-30}
ID=(0,20,100)
def cap(x,l=20,u=100):
    return max(l,min(x,u))
def step(x,a):
    return cap(x+D[a])
def trajectory(h,x=70):
    return list(accumulate(h,step,initial=x))
def run(h,x=70):
    return reduce(step,h,x)
def rounded_score(x,n=7):
    # four decimal places. Here the exact rationals never have half ties.
    return round(10000*(F(41,100)+F(23*x,10000)+min(F(11,100),F(n,150))))
def vote(x):
    return x>=65
def apply(m,x):
    s,l,u=m
    return cap(x+s,l,u)
def compose(m,n):
    return (m[0]+n[0],apply(n,m[1]),apply(n,m[2]))
def single(a):
    return D[a],step(20,a),step(100,a)
def summary(h):
    return reduce(compose,map(single,h),ID)
def canonical(m):
    return m if m[1]!=m[2] else (0,m[1],m[1])

def check_maps():
    count=cuts=tests=0
    for n in range(9):
        for symbols in product('+-0',repeat=n):
            count+=1
            m=summary(symbols)
            for x in G:
                assert run(symbols,x)==apply(m,x)
                tests+=1
            for j in range(n+1):
                assert m==compose(summary(symbols[:j]),summary(symbols[j:]))
                cuts+=1
            prefix=list(accumulate(map(D.get,symbols),initial=0))
            assert m[2]-m[1]==max(0,80-max(prefix)+min(prefix))
    assert (count,tests,cuts)==(9841,167297,83653)
    return dict(words=count,pointTests=tests,cuts=cuts)

def closure(alphabet):
    # Inductively close all maps under appending one symbol (any finite length).
    history={ID:''}
    queue=deque([ID])
    while queue:
        a=queue.popleft()
        for action in alphabet:
            m=canonical(compose(a,single(action)))
            if m not in history:
                history[m]=history[a]+action
                queue.append(m)
    transformations={tuple(apply(m,x) for x in G):h for m,h in history.items()}
    assert len(history)==len(transformations)
    # Stronger than bounded word testing. Composition with arbitrary reachable maps.
    for m in history:
        for n in history:
            assert canonical(compose(m,n)) in history
    const=[h for v,h in transformations.items() if v[0]==v[-1]]
    return dict(maps=len(history),bits=ceil(log2(len(history))),
        constants=len(const),shortestReset=min(const,key=len),longestMinimal=max(map(len,history.values())),
        distinctRanks=dict(sorted(Counter(len(set(v)) for v in transformations).items())))

def witness(x,y,alphabet='-+',cut=65,exposure=False):
    # No path length cutoff. A visited vertex is a complete ordered pair.
    q=deque([(x,y,'')])
    seen=set()
    while q:
        a,b,h=q.popleft()
        if (a>=cut)!=(b>=cut):
            return h
        if a==b or (a,b) in seen or (exposure and a<cut):continue
        seen.add((a,b))
        for s in alphabet:q.append((step(a,s),step(b,s),h+s))
    return None

def pair_analysis(alphabet='-+',cut=65,exposure=False):
    out=[]
    for x,y in combinations(G,2):
        h=witness(x,y,alphabet,cut,exposure)
        out.append(dict(x=x,y=y,word=h,length=None if h is None else len(h)))
    hist=Counter(str(r['length']) for r in out)
    return dict(letters=alphabet,cut=cut,needsAdmission=exposure,states=1+sum(
        r['length']!=None for r in out if r['y']==r['x']+5),
        separated=len(out)-hist['None'],distances=dict(sorted(hist.items()))),out

def signatures():
    # A single evolving copy, inspecting a non-writing bit after every step.
    # Each seen cut splits an interval of starting weights. The maximum
    # over all words is a finite reachability question.
    def split(m):
        for j,x in enumerate(G):
            if vote(apply(m,x)):
                return (1<<(j-1)) if j else 0
        return 0
    q=deque([(ID,split(ID),'')])
    seen=set()
    best=(0,'')
    while q:
        m,bits,h=q.popleft()
        if (m,bits) in seen:continue
        seen.add((m,bits))
        if bits.bit_count()+1>best[0]:best=(bits.bit_count()+1,h)
        if m[1]==m[2]:continue
        for a in '+-':
            k=canonical(compose(m,single(a)))
            q.append((k,bits|split(k),h+a))
    groups=defaultdict(list)
    for x in G:groups[''.join(str(int(vote(v))) for v in trajectory(best[1],x))].append(x)
    assert len(groups)==best[0]
    return dict(searchStates=len(seen),maxClasses=best[0],example=best[1],initialWeightsByOutput=dict(groups))

def forks():
    rows=[]
    for n in range(1,8):
        by=defaultdict(list)
        for tail in product('+-',repeat=n-1):
            h='-'+''.join(tail)
            by[(h.count('+'),h[-1],run(h))].append(h)
        examples=[(x,y) for block in by.values() for x,y in combinations(block,2)
                  if vote(run(x[1:]))!=vote(run(y[1:]))]
        rows.append(dict(n=n,pairs=len(examples),examples=examples[:3]))
    # Identical whole transfer even from ALL starting weights, different after editing a leaf.
    for n in range(1,10):
        same=defaultdict(list)
        for parts in product('+-',repeat=n):
            h=''.join(parts)
            same[summary(h)].append(h)
        for m,block in same.items():
            for x,y in combinations(block,2):
                for j in range(n):
                    a,b=run(x[:j]+x[j+1:]),run(y[:j]+y[j+1:])
                    if x[j]==y[j] and vote(a)!=vote(b):
                        return rows,dict(x=x,y=y,map=m,removedIndex1=j+1,corrected=[a,b])
    raise AssertionError

def audit():
    assert all((rounded_score(x)>=6000)==vote(x) for x in G)
    cases=[]
    for positions in combinations(range(7),4):
        h=''.join('+' if i in positions else '-' for i in range(7))
        x,y=run(h,50),run(h,70)
        m=summary(h)
        assert m[0]==0 and compose(m,m)==m
        word=witness(x,y)
        label='merged' if x==y else ('visible' if word=='' else 'delayed')
        cases.append(dict(h=h,x=x,y=y,l=m[1],u=m[2],label=label,word=word,
                          gated=witness(x,y,exposure=True),positiveOnly=witness(x,y,'+'),
                          negativeOnly=witness(x,y,'-')))
    counts=Counter(r['label'] for r in cases)
    assert counts=={'visible':24,'delayed':9,'merged':2}
    ranges=[]
    for cut in range(20,110,5):
        ranges.append(dict(cut=cut,now=sum(r['x']<cut<=r['y'] for r in cases),
            ever=sum(witness(r['x'],r['y'],cut=cut)!=None for r in cases)))
    profiles=[]
    for a,exposure in [('-+',False),('+',False),('-',False),('-+',True),('-+r',False)]:
        stats,pairs=pair_analysis(a,exposure=exposure)
        profiles.append(stats)
        if a=='-+' and not exposure:original=pairs
    # All 35 have the same + and - counts in the tail. One extra ignore
    # determines whether an adaptive rule crosses its boundary. Find shortest
    # suffix, given fixed cut .60 and fixed long probe, without refusal events.
    q=deque([((40,80),0,0,'')])
    seen=set(); shortest=None
    while q:
        weights,pos,neg,h=q.popleft()
        if (weights,pos,neg) in seen:continue
        seen.add((weights,pos,neg))
        if 4+neg==4*(4+pos) and all(6000<=rounded_score(w,20)<6500 for w in weights):
            shortest=h;break
        if len(h)<20:
            for a in '+-':
                q.append((tuple(step(x,a) for x in weights),pos+(a=='+'),neg+(a=='-'),h+a))
    assert shortest and len(shortest)==17
    grid,edit=forks()
    return dict(checks=check_maps(),counts=dict(counts),orders=cases,cuts=ranges,
          pairProfiles=profiles,pairs=original,oneCopy=signatures(),grid=grid,equalMapEdit=edit,
          closure={a:closure(a) for a in ['+-','+-r']},shortestAdaptiveCommon=shortest)

def adaptive():
    # Each current, equal-output block is an interval of possible grid values.
    # Identical states are already indistinguishable forever and count only once.
    intervals=[G[i:j+1] for i in range(17) for j in range(i,17) if vote(G[i])==vote(G[j])]
    best={x:1 for x in intervals}
    lo,hi=G[:9],G[9:]
    history=[2]; policies=[]
    while True:
        newer=best.copy()
        choices={}
        for b in intervals:
            for a in '+-':
                t=sorted({step(w,a) for w in b})
                pieces=[tuple(w for w in t if vote(w)==g) for g in [False,True]]
                leaves=sum(best[p] for p in pieces if p)
                if leaves>newer[b]:
                    choices[b]=a
                    newer[b]=leaves
        if best==newer:break
        policies.append(choices)
        best=newer;history.append(best[lo]+best[hi])
    def tree(states):
        block=tuple(states.values())
        if len(block)==1:return dict(original=next(iter(states)))
        action=next(row[block] for row in reversed(policies) if block in row)
        branches={}
        for g in (0,1):
            t={i:step(x,action) for i,x in states.items() if int(vote(step(x,action)))==g}
            if t:
                assert len(t)==len(set(t.values()))
                branches[str(g)]=tree(t)
        return dict(action=action,children=branches)
    root={str(g):tree({x:x for x in G if vote(x)==g}) for g in [0,1]}
    depths=[]
    for x in G:
        node=root[str(int(vote(x)))];t=x;d=0
        while 'action' in node:
            t=step(t,node['action']);d+=1;node=node['children'][str(int(vote(t)))]
        assert x==node['original']
        depths.append(d)
    assert max(depths)==len(history)-1==7
    return dict(low=best[lo],high=best[hi],trajectory=history,maximum=history[-1],tree=root,depths=depths)

def passive(p,start,horizon=60):
    # Common external opportunities; p is probability to bypass a *soft*
    # skip via an independently supplied, admissible strong invitation.
    # This is an abstract experiment, NOT a production policy.
    a,b=start
    assert a<b and vote(a)==vote(b)
    state={start:F(1)}
    hits=lost=F(0)
    out=[]
    for k in range(horizon+1):
        assert hits+lost+sum(state.values())==1
        out.append([float(hits),float(lost)])
        new=defaultdict(F)
        for (x,y),mass in state.items():
            prob=F(1) if vote(x) else p
            if prob<1:new[x,y]+=mass*(1-prob)
            if prob==0:continue
            for s in '-+':
                u,v=step(x,s),step(y,s)
                f=mass*prob/2
                if u==v:lost+=f
                elif vote(u)!=vote(v):hits+=f
                else:new[u,v]+=f
        state=new
    return out

def eventual(pos=True):
    # Exact linear system over Q. If there is no exogenous access, a
    # below-cut pair is absorbing with zero probability of ever separating.
    live=[pair for pair in combinations(G,2) if vote(pair[0])==vote(pair[1]) and (pos or vote(pair[0]))]
    matrix=[]
    for i,pair in enumerate(live):
        row=[F(0)]*(len(live)+1)
        row[i]=F(2)
        for a in '+-':
            u,v=(step(x,a) for x in pair)
            if vote(u)!=vote(v):row[-1]+=1
            elif (u,v) in live:row[live.index((u,v))]-=1
        matrix.append(row)
    for j,row in enumerate(matrix):
        assert row[j]
        matrix[j]=row=[v/row[j] for v in row]
        for k,q in enumerate(matrix):
            if k!=j and q[j]:
                matrix[k]=[m-q[j]*n for m,n in zip(q,row)]
    return {pair:row[-1] for pair,row in zip(live,matrix)}

def observation():
    yes,no=eventual(),eventual(False)
    curves=[]
    for start in [(50,55),(50,60),(65,70)]:
        for prob in [F(0),F(1,100),F(1,20),F(1,5),F(1,2),F(1)]:
            z=(yes if prob else no).get(start,F(0))
            series=passive(prob,start,60)
            assert series[-1][0]<=float(z)+1e-13
            curves.append(dict(pair=list(start),p=float(prob),eventual=float(z),exact=str(z),
                               series=[[round(a,10),round(b,10)] for a,b in series]))
    return {'curves':curves,'adaptive':adaptive()}

def hidden_scores(steps=10):
    # An experimenter observes the gate bit at every opportunity, but no
    # feedback symbol, no ledger and no indication of independent openings.
    # Propagate integer probabilities over (weight, binary record) exactly.
    out=[]
    for p in (F(0),F(1,100),F(1,5),F(1)):
        den=2*p.denominator
        def dist(start):
            v={(start,''):1};laws=[]
            for k in range(steps+1):
                law=Counter()
                new=Counter()
                for (x,h),count in v.items():
                    g=int(vote(x));seq=h+str(g)
                    law[seq]+=count
                    c=p.denominator if g else p.numerator
                    if c<p.denominator:new[x,seq]+=2*(p.denominator-c)*count
                    if c>0:
                        for a in '+-':new[step(x,a),seq]+=c*count
                assert sum(law.values())==den**k
                laws.append(law);v=new
            return laws
        laws={x:dist(x) for x in [50,55,60,65,70]}
        for x,y in [(50,55),(50,60),(65,70)]:
            v=passive(p,(x,y),steps)
            prev=F(0)
            for k,(a,b) in enumerate(zip(laws[x],laws[y],strict=True)):
                d=den**k
                tv=F(sum((a-b).values()),d)
                last=F(abs(sum(z for h,z in a.items() if h[-1]=='1')-
                           sum(z for h,z in b.items() if h[-1]=='1')),d)
                assert last<=tv and prev<=tv and float(tv)<=v[k][0]+1e-12
                prev=tv
                if k in [1,2,3,5,10]:
                    out.append(dict(pair=[x,y],p=float(p),steps=k,TV=float(tv),last=float(last),
                        knownCoupling=v[k][0],optimalAccuracy=float((1+tv)/2)))
    return out
