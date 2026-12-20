"""Finite check of the multi-interval criterion on fixed examples.
No solver, no private data. A transducer returns None iff a test is illegal.
Markers may be put on at most d positions. Empty mark is '.'.
"""
from collections import deque,Counter
from itertools import product
from math import ceil
from dataclasses import dataclass

def mul(a,b):
    return tuple(b[s] for s in a)  # read a then b

def local(e,v):
    return mul(e,e)==e and mul(e,v)==v and mul(v,e)==v

class Machine:
    def __init__(self,n,alphabet,marks,init,step,read):
        self.states=tuple(range(n));self.alphabet=alphabet;self.marks=marks
        self.init=init;self.read=read
        self.ts={(x,u):tuple(step(q,x,u) for q in self.states) for x in alphabet for u in marks}
        assert all(s in self.states for v in self.ts.values() for s in v)
    def effect(self,w,marks=None):
        v=self.states
        if marks is None:marks='.'*len(w)
        assert len(marks)==len(w)
        for x,u in zip(w,marks):v=mul(v,self.ts[x,u])
        return v
    def output(self,w,q):
        return self.read(self.effect(w,q)[self.init])
    def split(self,a,b):
        i,j=map(self.read,(a,b))
        return i is not None and j is not None and i!=j

def search(M,d):
    """Closure of four transformations plus a bounded counter.
    All history/legality constraints are components of M.  Instances here
    have no free side channel. For a letterwise side symbol allow pairs
    (x,y) with equal side component and add the side DFA to the product.
    """
    I=M.states
    start=(I,I,I,I,0)
    trace={start:('','','')}
    todo=deque([start])
    options={}
    while todo:
        v=todo.popleft()
        u,vv,a,b,k=v
        x,y,z=trace[v]
        if k and u==vv and a!=b and local(u,a) and local(u,b):
            # One example per ordered (marked transformation pair, cost).
            options.setdefault((a,b,k),(x,y,z))
        for c,f,m in product(M.alphabet,M.alphabet,M.marks):
            kk=k+(m!='.')
            if kk>d:continue
            new=(mul(u,M.ts[c,'.']),mul(vv,M.ts[f,'.']),mul(a,M.ts[c,m]),mul(b,M.ts[f,m]),kk)
            if new not in trace:
                trace[new]=(x+c,y+f,z+m)
                todo.append(new)
    start=(M.init,M.init,0,0)
    paths={start:()}
    todo=deque([start])
    best=None
    ops=[(M.ts[c,m],M.ts[c,m],int(m!='.'),0,(c,c,m)) for c,m in product(M.alphabet,M.marks)]
    ops.extend((a,b,k,1,w) for (a,b,k),w in options.items())
    while todo:
        state=todo.popleft()
        l,r,k,t=state
        if M.split(l,r) and (best is None or (t,k)<best[:2]):
            best=(t,k,paths[state])
        for a,b,c,h,w in ops:
            if k+c>d:continue
            s=(a[l],b[r],k+c,t+h)
            if s not in paths:
                paths[s]=paths[state]+((h,*w),)
                todo.append(s)
    return dict(tuples=len(trace),options=len(options),contextStates=len(paths),
                leastIntervals=None if best is None else best[0],
                witness=None if best is None else best[2])

def replay(M,template,m):
    # Witness tuples are (repeat?, family0, family1, marked pattern).
    # Each marked pattern is the same in both alternatives.
    assert any(s[0] for s in template)
    for repeat,a,b,q in template:
        assert len(a)==len(b)==len(q)
        if repeat:
            e=M.effect(a)
            assert e==M.effect(b) and all(local(e,M.effect(w,q)) for w in (a,b))
        else:assert a==b
    expected={}
    tests=0
    for code in product((0,1),repeat=m):
        x=''.join(''.join((a,b)[bit] for bit in code) if h else a for h,a,b,_ in template)
        for i,bit in enumerate(code):
            q=''.join('.'*(i*len(z))+z+'.'*((m-1-i)*len(z)) if h else z for h,_,_,z in template)
            y=M.output(x,q)
            assert y is not None and expected.setdefault(bit,y)==y
            tests+=1
    assert expected[0]!=expected[1]
    return dict(m=m,n=len(x),tests=tests,labels=[expected[0],expected[1]])

def two():
    # A selected bit on each side of #. A test is only legal if they agree.
    # 0 waiting, 1/2 got left, 3/4 after #, 5/6 done, 7 invalid
    def step(q,x,m):
        if x=='#':return q+2 if m=='.' and q in (1,2) else 7
        if m=='.':return q
        if q==0:return 1+int(x)
        if q==3+int(x):return q+2
        return 7
    return Machine(8,'01#','.?',0,step,lambda s:s-5 if s in (5,6) else None)

def shift():
    # Histories have two 1s, marker must point to one of them.
    # 0 waiting, 1/2 first unmarked/marked, 3/4 first/second selected, 5 dead
    def step(q,x,m):
        if x=='0':return q if m=='.' else 5
        if q==0:return 1+(m!='.')
        if q==1 and m=='?':return 4
        if q==2 and m=='.':return 3
        return 5
    return Machine(6,'01','.?',0,step,lambda s:s-3 if s in (3,4) else None)

def index():
    def step(q,x,m):
        return q if m=='.' else (1+int(x) if q==0 else 3)
    return Machine(4,'01','.?',0,step,lambda s:s-1 if s in (1,2) else None)

def anchored():
    # '!' compulsory on absolute position one, then a single '?'
    def step(q,x,m):
        if q==0:return 1 if m=='!' else 4
        if m=='.':return q
        if m=='?' and q==1:return 2+int(x)
        return 4
    return Machine(5,'01','.!?',0,step,lambda s:s-2 if s in (2,3) else None)

def saturated():
    def step(q,x,m):
        if q==17:return q
        if m=='.':return min(16,max(0,q+(3 if x=='+' else -4)))
        if x==m:return q
        return 17
    return Machine(18,'+-','.+-',10,step,lambda s:int(s>=9) if s<=16 else None)

def audit():
    out={}
    for name,create,d,expected in [('INDEX',index,1,1),('anchored',anchored,2,1),
            ('shift',shift,1,None),('two',two,2,2),('twoLimited',two,1,None)]:
        M=create()
        r=search(M,d)
        assert r['leastIntervals']==expected
        if expected:r['direct']=replay(M,r['witness'],8)
        out[name]=r
    P,Q='-+++-+-','-++-++-'
    M=saturated()
    template=((1,P+P+P,P+Q+P,'.'*7+'-....+.'+'.'*7),)
    out['saturated']=dict(witness=template,direct=replay(M,template,7))
    return out
if __name__=='__main__':print(audit())
