"""One direction, at most k neutralizations on a fixed lattice.
The caller supplies legal positions of the promised sign.  No validation
oracle is included in the stored summary or assumed in the decoder.
The codec returns mathematical bits as an ASCII string for inspection.
"""
from itertools import combinations,product
from math import comb
import random
from algebra import D,cap,run,summary,vote
from cutoffs import SameSign

def gamma(x):
    assert x>=1
    b=bin(x)[2:]
    return '0'*(len(b)-1)+b

def encode(h,a,k):
    assert 1<=k<=len(h) and a in '+-'
    s=SameSign(k*abs(D[a]),1 if a=='-' else -1)
    for v in h:s.push(D[v])
    events=[]
    for loss,latest in s.parts:
        if loss:events.append(loss)
        events.extend((t,u,0) for u,t in latest.items())
    events.sort()
    # header incl. whether the left boundary discards adjustments before it
    fields=[str(int(a=='+')),gamma(k),gamma(s.n),format((s.x-20)//5,'05b'),
            str(int(s.parts[0][0] is not None)),gamma(len(events)+1)]
    t0=0
    for t,u,l in events:
        assert 0<=u<=80 and l<=30 and 0<=l and u%5==l%5==0
        fields.extend((gamma(t-t0),format(u//5,'05b'),format(l//5,'03b')))
        t0=t
    return ''.join(fields)

def unpack(bits):
    pos=0
    def take(m):
        nonlocal pos
        v=bits[pos:pos+m];pos+=m
        assert len(v)==m
        return int(v,2)
    def get():
        z=0
        while not take(1):z+=1
        return (1<<z)+(take(z) if z else 0)
    a='-+'[take(1)]
    k,n=get(),get()
    x=20+take(5)*5
    skipped=take(1)
    size=get()-1
    events=[];t=0
    for _ in range(size):
        t+=get()
        events.append((t,take(5)*5,take(3)*5))
    assert pos==len(bits) and t<=n
    assert not skipped or events[0][2]>0
    return a,k,n,x,skipped,events

def answer(decoded,edits):
    a,k,n,x,skipped,events=decoded
    assert len(set(edits))==len(edits)<=k and all(1<=t<=n for t in edits)
    start=events[0][0] if skipped else 1
    amp=abs(D[a]);delta=0
    # Independent merge of query and constraint list (positions 1-based).
    times=[t for t in sorted(edits) if t>=start]
    j=0
    for t,h,loss in events:
        while j<len(times) and times[j]<=t:
            delta+=amp;j+=1
        delta=min(h,max(0,delta-loss))
    delta+=amp*(len(times)-j)
    return x+(delta if a=='-' else -delta)

def direct(h,a,edits):
    w=list(h)
    for t in edits:
        assert w[t-1]==a
        w[t-1]='0'
    return run(w)

def lower(a,m=9,r=4,pad=0):
    assert 1<=r<=m//2
    left,H,S,right=('---','++++---','-------','++') if a=='-' else ('++','---++++','+++++++','--+')
    left=left[0]*pad+left
    k=7*(r-1)+1
    cases=[];fingerprints=set()
    for markers in combinations(range(m),r):
        s=set(markers)
        h=left+''.join(S if j in s else H for j in range(m))+right
        assert run(h)==(50 if a=='-' else 75)
        fingerprints.add((summary(h),h.count('+'),h[-1]))
        bits=encode(h,a,k)
        cases.append((s,h,unpack(bits),bits))
    assert len(fingerprints)==1
    assert len({c[-1] for c in cases})==len(cases)==comb(m,r)
    hist={};sample=None
    for A,B in combinations(cases,2):
        j=max(A[0]^B[0])
        later=sorted(t for t in A[0] if t>j)
        assert later==sorted(t for t in B[0] if t>j)
        edits=[len(left)+7*(j+1)]
        for u in later:edits.extend(range(len(left)+7*u+1,len(left)+7*u+8))
        assert len(edits)<=k
        results=[]
        for s,h,p,_ in (A,B):
            y=answer(p,edits)
            expected=(50 if j in s else 70) if a=='-' else (75 if j in s else 60)
            assert y==direct(h,a,edits)==expected
            results.append(y)
        assert vote(results[0])!=vote(results[1])
        hist[len(edits)]=hist.get(len(edits),0)+1
        if len(edits)==k and sample is None:
            sample=dict(S1=sorted(i+1 for i in A[0]),S2=sorted(i+1 for i in B[0]),
                testBlock=j+1,edits=edits,outcomes=results)
    assert sum(hist.values())==comb(len(cases),2) and k in hist
    return dict(sign=a,length=len(h),blocks=m,resets=r,budget=k,words=len(cases),
                comparatorCount=sum(hist.values()),used=hist,minBits=(len(cases)-1).bit_length(),
                example=sample)

def augmented(a,r=3,width=3):
    # Encode r groups of 2^width blocks, one S-position per group.
    # The predictor for bit i only sees bits[:i], never other positions.
    left,H,S,right=('---','++++---','-------','++') if a=='-' else ('++','---++++','+++++++','--+')
    group=1<<width;size=width*r;k=7*(r-1)+1
    def query(prefix):
        b,j=divmod(len(prefix),width)
        higher=int(prefix[b*width:] or '0',2)
        g=r-1-b
        cutoff=(2*higher+1)<<(width-j-1)
        target=group*g+cutoff
        edits=[len(left)+7*(target+1)]
        for t in range(b):
            idx=(r-1-t)*group+int(prefix[t*width:(t+1)*width],2)
            edits.extend(range(len(left)+7*idx+1,len(left)+7*idx+8))
        assert len(edits)<=k
        return edits
    tried=0
    for i in range(1<<size):
        bits=format(i,'0%db'%size)
        markers={(r-1-t)*group+int(bits[t*width:(t+1)*width],2) for t in range(r)}
        h=left+''.join(S if j in markers else H for j in range(r*group))+right
        code=unpack(encode(h,a,k))
        for u,y in enumerate(bits):
            pos=query(bits[:u])
            out=answer(code,pos)
            assert out==direct(h,a,pos)
            assert int(y)==(int(not vote(out)) if a=='-' else int(vote(out)))
            tried+=1
    return dict(words=1<<size,sign=a,messages=size,queries=tried,length=len(h),budget=k)

def study():
    counts=words=0
    for n in range(1,9):
        for h in map(''.join,product('+-',repeat=n)):
            words+=1
            for a in '-+':
                legal=[i+1 for i,b in enumerate(h) if b==a]
                for k in range(1,min(4,n)+1):
                    p=unpack(encode(h,a,k))
                    for j in range(min(k,len(legal))+1):
                        for edits in combinations(legal,j):
                            assert answer(p,edits)==direct(h,a,edits)
                            counts+=1
    rand=random.Random(121957)
    rnd=0
    for _ in range(380):
        n=rand.randrange(7,700)
        h=''.join(rand.choices('+-0r',k=n))
        for a in '-+':
            legal=[i+1 for i,b in enumerate(h) if b==a]
            for k in sorted({1,rand.randint(1,n),max(1,n//20),n}):
                p=unpack(encode(h,a,k))
                for m in (0,min(k,len(legal)),rand.randint(0,min(k,len(legal)))):
                    z=rand.sample(legal,m)
                    assert answer(p,z)==direct(h,a,z);rnd+=1
    families=[lower(a) for a in '-+']
    pads=sum(lower(a,5,2,p)['comparatorCount'] for a in '-+' for p in range(1,7))
    return dict(binaryWords=words,subsets=counts,randomChecks=rnd,families=families,paddedPairs=pads,
                augmented=[augmented(a) for a in '-+'])

if __name__=='__main__':print(study())
