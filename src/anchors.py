"""Direct four-anchor test C5, using deterministic inputs as test cases.
The proof also allows a functional nondeterministic graph. Main-graph
cost is the number of nonblank marks unless mode='dense'.
"""
from itertools import product
from heapq import heappop,heappush
from random import Random
from collections import Counter
from monoid import Machine,index,anchored,shift,two,search

def shortest(start,goal,neighbors):
    # Lexicographic: number of marks, then expanded length.
    dist={start:(0,0)}
    todo=[(0,0,start)]
    back={}
    while todo:
        c,d,v=heappop(todo)
        if (c,d)!=dist[v]:continue
        if goal(v):
            path=[]
            while v!=start:
                u,tag=back[v]
                path.append(tag)
                v=u
            return c,d,path[::-1]
        for new,a,b,tag in neighbors(v):
            pair=(c+a,d+b)
            if new in dist and dist[new]<=pair:continue
            dist[new]=pair
            heappush(todo,(*pair,new));back[new]=(v,tag)
    return None

def interval(M,s,t,dense):
    # Loop checks for X0 and X1, each on s0,s1,t0,t1. Two active paths at end.
    entry=s+t+s+t+s+(0,)
    end=s+t+s+t+t+(1,)
    choices=M.marks if dense else '.'
    cols=list(product(M.alphabet,M.alphabet,choices,M.marks,choices))
    def edges(st):
        a,b,c,d,e,f,g,h,x,y,used=st
        for v,w,l,z,r in cols:
            VL=M.ts[v,l];VR=M.ts[v,r];WL=M.ts[w,l];WR=M.ts[w,r]
            yield ((VL[a],VL[b],VR[c],VR[d],WL[e],WL[f],WR[g],WR[h],
                M.ts[v,z][x],M.ts[w,z][y],int(used or dense or z!='.')),
                int(not dense and z!='.'),1,(v,w,l,z,r))
    hit=shortest(entry,lambda v:v==end,edges)
    if hit is None:return None
    k,n,path=hit
    return k,n,tuple(''.join(t) for t in zip(*path))

def direct(M,dense=False):
    nodes=tuple(product(M.states,repeat=2))
    def edges(s):
        for c,z in product(M.alphabet,M.marks):
            g=M.ts[c,z]
            yield (g[s[0]],g[s[1]]),int(not dense and z!='.'),1,(0,c,c,z,z,z)
        for t in nodes:
            if s[0]==s[1] and t[0]==t[1]:continue # context X0 achieves it
            tag=interval(M,s,t,dense)
            if tag is None:continue
            a,b,w=tag
            yield t,a,b,(1,*w)
    return shortest((M.init,M.init),lambda s:M.split(*s),edges)

def check(M,hit,dense=False,m=4):
    if hit is None:return dict(cost=None)
    price,n,path=hit
    tested=0
    bybit={};questions={}
    for h in product((0,1),repeat=m):
        hist=''.join(''.join((x,y)[i] for i in h) if mode else x
            for mode,x,y,l,q,r in path)
        for j,bit in enumerate(h):
            probe=''.join((l*j+q+r*(m-j-1)) if mode else q
                for mode,x,y,l,q,r in path)
            out=M.output(hist,probe)
            assert len(probe)==len(hist) and out is not None
            assert questions.setdefault(j,probe)==probe
            assert bybit.setdefault(bit,out)==out
            if not dense:assert sum(x!='.' for x in probe)==price
            tested+=1
    assert bybit[0]!=bybit[1]
    return dict(cost=price,size=n,certificate=path,probes=tested)

def zoned():
    def go(s,x,m):
        if m=='l' and s==0:return s
        if m=='?' and s==0:return int(x)+1
        if m=='r' and s in (1,2):return s
        return 3
    return Machine(4,'01','.l?r',0,go,lambda s:s-1 if s in (1,2) else None)

def audit():
    labels=Counter();tested=0
    for n,rows in [(2,range(2**8)),(3,Random(283).sample(range(3**12),15))]:
        for code in rows:
            def step(s,x,z):
                i=(int(x)*2+(z=='?'))*n+s
                return (code//(n**i))%n
            M=Machine(n,'01','.?',0,step,lambda s:None if s==2 else s)
            new=direct(M)
            if new:
                check(M,new,m=3)
                labels[str(new[0])]+=1
            else:labels['noTemplate']+=1
            for d in (1,2):
                classic=search(M,d)['leastIntervals'] is not None
                assert classic==(new is not None and new[0]<=d),(code,d,new)
                tested+=1
    examples={}
    for name,create,want in [('index',index,1),('anchored',anchored,2),
        ('shift',shift,None),('two',two,2),('zoned',zoned,None)]:
        M=create();value=check(M,direct(M))
        assert value['cost']==want
        examples[name]=value
    r=check(zoned(),direct(zoned(),True),True)
    assert r['cost']==0
    examples['zonedWithoutBudget']=r
    return dict(comparedToMonoid=tested,leastBudget=dict(labels),examples=examples)
if __name__=='__main__':print(audit())
