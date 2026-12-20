"""Finite-state consecutive observations, full binary words, fixed query count.
Build the complete transformation monoid with the set of live suffixes.
The growth, entropy and rate calculations here are demonstrations on small
machines. The proof in 15_release.md is independent of numerical eigenvalues.
"""
from collections import deque,defaultdict
from itertools import product,combinations
from math import log2
from fractions import Fraction as F

MACHINES={
  'off':((-1,-1),),
  'echo':((-1,0),),
  'open':((0,0),),
  'firstOne':((-1,1),(1,1)),
  'mark11':((2,1),(2,4),(2,3),(2,-1),(4,4)),
  'mark00':((1,2),(4,2),(3,2),(-1,2),(4,4)),
  'pair':((1,0),(-1,0)),
  'twoZeros':((1,0),(-1,1)),
}
def image(T,S):return frozenset(T[x] for x in S if T[x]>=0)
def compose(left,right):
    f,s=left;g,t=right
    return tuple(-1 if x<0 else g[x] for x in f),image(g,s)|t
def identity(d):return tuple(range(d)),frozenset()
def letter(A,a):
    v=tuple(r[a] for r in A)
    return v,frozenset([v[0]] if v[0]>=0 else [])
def read(A,x):
    out=identity(len(A))
    for a in x:out=compose(out,letter(A,a))
    return out
def monoid(A):
    start=identity(len(A))
    reps=[''];idx={start:0};T=[start];E=[]
    for i,x in enumerate(T):
        row=[]
        for a in (0,1):
            y=compose(x,letter(A,a))
            if y not in idx:
                idx[y]=len(T);reps.append(reps[i]+str(a));T.append(y)
            row.append(idx[y])
        E.append(tuple(row))
    return T,E,reps
def reach(E,i):
    seen={i};q=[i]
    for v in q:
        for j in E[v]:
            if j not in seen:seen.add(j);q.append(j)
    return seen
def classify(E):
    # Every vertex is reachable from the empty word. Component entropy
    # propagates along the condensation in the direction of reachability.
    n=len(E);R=[reach(E,i) for i in range(n)]
    lams=[0.0]*n;unbounded=[False]*n;positive=[False]*n
    seen=set()
    for i in range(n):
        if i in seen:continue
        scc=sorted(j for j in R[i] if i in R[j])
        seen.update(scc)
        e=[[scc.index(j) for j in E[k] if j in scc] for k in scc]
        if not e[0]:continue
        exp=any(len(row)>1 for row in e)
        if exp:
            # Collatz bounds on the spectral radius of I+M, with exact
            # integer iterates, then convert to float for displaying rates.
            v=[1]*len(scc)
            for _ in range(800):
                w=[v[a]+sum(v[j] for j in row) for a,row in enumerate(e)]
                ratio=[F(x,y)-1 for x,y in zip(w,v)]
                v=w
                if max(ratio)-min(ratio)<F(1,10**13):break
            assert max(ratio)-min(ratio)<F(1,10**13)
            rate=log2(float((max(ratio)+min(ratio))/2))
        else:rate=0.0
        for j in R[i]:
            unbounded[j]=True
            positive[j]|=exp
            lams[j]=max(lams[j],rate)
    return unbounded,positive,lams

def graph(A):
    T,E,reps=monoid(A)
    unb,positive,lams=classify(E)
    states=sorted({s for f,s in T},key=lambda s:(len(s),sorted(s)))
    kinf=[set() for _ in states];kexp=[{} for _ in states]
    for i,S in enumerate(states):
        for r,(f,u) in enumerate(T):
            if not unb[r]:continue
            end=image(f,S)|u
            for g,w in T:
                if not image(g,end):
                    j=states.index(w)
                    kinf[i].add(j)
                    if positive[r]:
                        kexp[i][j]=max(kexp[i].get(j,0),lams[r])
    assert all(set(row)<=s for row,s in zip(kexp,kinf))
    return T,E,reps,states,kinf,kexp,lams
def path(E,h):
    v={0}
    for _ in range(h):v={j for i in v for j in E[i]}
    return bool(v)
def rate(E,h):
    n=len(E);best=0.;witness=None
    for s in sorted(reach(E,0)):
        current={s:0.}
        for k in range(1,n+1):
            if s==0 and current:
                ans=(k-h)/(1+min(current.values()))
                if ans>best:best=ans;witness=('path',k)
            nxt={}
            for i,x in current.items():
                for j,a in E[i].items():nxt[j]=min(nxt.get(j,1e99),x+1/a)
            if s in nxt:
                ans=k/nxt[s]
                if ans>best:best=ans;witness=('cycle',k)
            current=nxt
    assert (best>0)==path(E,h)
    return dict(bitsPerSymbol=round(best,10),witness=witness)
def spans(A,x):
    out=[]
    for i in range(len(x)):
        s=0
        for j in range(i,len(x)):
            s=A[s][x[j]]
            if s<0:break
        out.append((i,j))
    return out

def exhaustive():
    # independently enumerate all choices of h readouts versus all
    # integral residual weights in the interval dual (small exact cases).
    test=0;types=set();touch=0;graphs=0
    for tab in product((-1,0,1),repeat=4):
        A=(tab[:2],tab[2:]);T,E,reps,V,G,H,lams=graph(A)
        for h in (1,2,3):
            rate(H,h);graphs+=1
        for x in product((0,1),repeat=5):
            z=spans(A,x)
            for i in range(5):
                s=read(A,x[:i+1])[1]
                for j in range(i+1,5):
                    f=read(A,x[i+1:j])[0]
                    assert bool(image(f,s))==any(l<=i and r>=j for l,r in z)
                    touch+=1
            types.add(tuple((1<<(j+1))-(1<<i) for i,j in z))
    for z in sorted(types):
        def tot(w,mask):return sum(c for j,c in enumerate(w) if (mask>>j)&1)
        V={t:max(tot(t,k) for k in z) for t in product(range(3),repeat=5)}
        subset={0}
        for h in (1,2,3):
            subset={s|k for s in subset for k in z}
            for w in V:
                true=sum(w)-max(tot(w,s) for s in subset)
                dual=max(sum(v)-h*V[v] for v in product(*(range(a+1) for a in w)))
                assert true==dual
                test+=1
    return dict(transitionTables=81,rates=graphs,touchingPredicates=touch,
                 intervalFamilies=len(types),coverageTests=test)

def audit():
    report={}
    for name,A in MACHINES.items():
        T,E,reps,states,G,H,lams=graph(A)
        claims=[]
        for h in (1,2,3):
            kind='linear' if path(H,h) else ('log' if path(G,h) else 'bounded')
            claims.append(dict(h=h,order=kind,**rate(H,h)))
        report[name]=dict(transitions=A,types=len(T),active=[sorted(s) for s in states],
            infiniteEdges=[sorted(z) for z in G],
            exponentialEdges=[{str(j):round(v,10) for j,v in z.items()} for z in H],result=claims)
    a=log2((1+5**.5)/2)
    for k in ('mark11','mark00'):
        got=report[k]['result']
        assert abs(got[0]['bitsPerSymbol']-a/(1+a))<1e-9
        assert got[1]['order']=='bounded'
    assert all(r['order']=='log' for r in report['firstOne']['result'][:1])
    assert all(r['bitsPerSymbol']==1 for r in report['echo']['result'])
    return dict(examples=report,enumerated=exhaustive())

if __name__=='__main__':
    data=audit()
    for k,v in data['examples'].items():print(k,v['types'],v['result'])
    print(data['enumerated'])
