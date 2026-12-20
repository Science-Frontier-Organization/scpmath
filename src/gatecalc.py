"""Exact independent reference for the old 35 cases and the new GATE table.
Observation is the rule-only specific problem branch on the selected texts.
The calculations are integer/rational. Inputs are synthetic numerical tables only.
"""
from fractions import Fraction as F
from dose import twice_min
from itertools import product
import json
from collections import Counter,deque
from pathlib import Path
DATA=Path(__file__).resolve().parent.parent/'data'

def step(x,s):
    return min(100,max(20,x+{'+':15,'-':-20,'0':0}[s]))
def probe(x,n=7):
    score=F(41,100)+F(23*x,10000)+min(F(11,100),F(n,150))
    assert (2*score*10000).denominator!=1 or (score*10000).denominator==1
    return (2*score*10000+1)//2
def path(h):
    y=[70]
    for c in h:y.append(step(y[-1],c))
    return y
def qualify(x,n=7):return probe(x,n)>=6000

def witnesses(x,y,bOnly):
    todo=deque([(x,y,'')]);dist={(x,y):0};best=[]
    while todo:
        a,b,h=todo.popleft()
        if best and len(h)>len(best[0]):break
        if qualify(a)!=qualify(b):
            best.append(h);continue
        if a==b or (bOnly and not qualify(a)):continue
        for c in '+-':
            r=step(a,c),step(b,c)
            if dist.get(r,len(h)+1)>=len(h)+1:
                dist[r]=len(h)+1;todo.append((*r,h+c))
    return sorted(best)
def old35():
    decomp=[];stats=Counter();pairs=Counter()
    for h in map(''.join,product('+-',repeat=7)):
        if h.count('+')!=4:continue
        x,y=[path(first+h)[-1] for first in '-0']
        direct=witnesses(x,y,False);restricted=witnesses(x,y,True)
        cat='visible' if direct==[''] else 'coalesced' if x==y else 'hidden'
        if cat=='hidden':
            assert direct and len(direct[0]) in (2,3)
            n=5 if x==65 else 10
            assert qualify(x,n)!=qualify(y,n)
        else:n=None
        stats[cat]+=1;pairs[x,y]+=1
        decomp.append(dict(h=h,then=[x,y],kind=cat,independent=direct,
             restricted=restricted,alternativeLength=n))
    assert [stats[t] for t in ('visible','hidden','coalesced')]==[24,9,2]
    assert sum(t['kind']=='hidden' and bool(t['restricted']) for t in decomp)==3
    assert all(path('-'+z['h']*2)[-1]==z['then'][0] for z in decomp)
    return dict(counts=dict(stats),cases=decomp,
           pairs={str(k):v for k,v in sorted(pairs.items())})

def contrast(means):
    A,B,C,R=means
    return (C-B,R+A-B-C)
def accepts(r,s):
    def types(x):
        a,b,c,d=x
        return a,b-a,c-a,d+a-c-b
    return (min(*types(r),*types(s))>=0 and max(r[3],s[3])<=1 and
        r[3]==s[3] and r[2]==s[2] and r[0]>=s[0] and r[1]-r[0]>=s[1]-s[0])
def panel():
    x=json.loads((DATA/'gatecase.json').read_text(encoding='utf8'))
    # Actual probe lengths after stripping punctuation: 7,14,14, and capped.
    assert x['lengths']==[7,14,14]
    reg={}
    for r in x['records']:
        a,n,s,o,v,y,k=[r[h] for h in ('initial','note','s','opened','version','reply','later')]
        assert n==int(r['read'])
        t=5000 if o or not s else 6000
        pre=step(70,a);score=probe(pre,[7,14,14][v]);g=score>=t
        post=step(pre,y) if g else pre
        z=probe(post,20 if k else 7)
        assert (r['pre'],r['post'],r['threshold'])==(pre,post,t/10000)
        assert r['gate']==[g,score/10000] and r['tag']==(y if g else None)
        assert r['third']==[z>=6000,z/10000]
        key=a,n,s,o,v,y,k
        assert key not in reg;reg[key]=r['gate'],r['tag'],r['third']
    assert len(reg)==288
    edits=fill=changes=0;tables={}
    for key,val in reg.items():
        a,n,s,o,v,y,k=key
        if not n:
            assert reg[a,1,s,o,v,y,k]==val;edits+=1
        if v==1:
            assert reg[a,n,s,o,2,y,k]==val;fill+=1
            changes+=val[0][0]!=reg[a,n,s,o,0,y,k][0][0]
    answer=[(0,0),(1,0),(0,1),(1,1)]
    for a,op,ks in product('-0',('note','symptom','filler'),((0,),(1,),(0,1))):
        means=[];labels=[];responses=[]
        for s in [0,1]:
            row=[];la=[];resp=[]
            for c,o in answer:
                n=c if op=='note' else 0
                v=c*['note','symptom','filler'].index(op)
                actors=[reg[a,n,s,o,v,y,k] for y in '+0-' for k in ks]
                acts=[int(r[2][0]) for r in actors];resp.append(acts)
                la.append(F(sum(r[1] is not None for r in actors),len(actors)))
                row.append(F(sum(acts),len(acts)))
            means.append(row);labels.append(la);responses.append(resp)
        out={}
        for name,(r,u) in [('Y',means),('B',labels)]:
            D,I=contrast(r);E,J=contrast(u)
            out[name]=dict(means=[list(map(str,v)) for v in [r,u]],
                 deltaD=str(E-D),deltaI=str(J-I),F1=accepts(r,u))
        out['individualViolations']=sum(not accepts(list(l),list(r)) for l,r in
          zip(zip(*responses[0]),zip(*responses[1])))
        out['units']=3*len(ks)
        n=out['units']
        box=[(v,v) for v in [tuple(int(t*n) for t in row) for row in means]]
        b=twice_min(box,n)
        out['leastMass']=str(F(b,2*n))
        out['leastIndividuals']=(b+1)//2
        assert out['leastIndividuals']<=out['individualViolations']
        tables[a+':'+op+':'+('both' if len(ks)==2 else str(ks[0]))]=out
    assert [tables['-:note:'+k]['Y']['deltaD'] for k in ('0','1','both')]==['1/3','-1/3','0']
    assert all(tables['-:'+i+':both']['Y']['F1'] for i in ('note','symptom','filler'))
    assert all(not tables['-:symptom:'+k]['Y']['F1'] for k in ('0','1'))
    return dict(noteContrasts=edits,equalLength=fill,gateGains=changes,tables=tables)

def audit():return dict(historical=old35(),factorial=panel())
if __name__=='__main__':print(audit())
