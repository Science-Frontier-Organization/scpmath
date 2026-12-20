"""Fresh R1-R5 checks in normalized units [0,16]; never imports the baseline."""
from itertools import product,combinations
from collections import Counter
from math import comb
from shocks import run,clip,profile,eval_profile,encode,decode
from blocks import P,Q,word,mixed

def play(h,positions=(),z=10):
    for i,u in enumerate(h):
        if i not in positions:z=clip(z+(3 if u=='+' else -4),16)
    return z

def single():
    # Directly generate a pulse at every position and every signed amplitude
    count=cuts=words=0
    for n in range(1,8):
        for d in product((-4,3,0),repeat=n):
            words+=1
            base=run(d,16,10)
            for amp in (-7,-3,1,4,9):
                ends=[run(d,16,10,tuple(amp if i==j else 0 for j in range(n))) for i in range(n)]
                delta=[abs(z-base) for z in ends]
                assert all((x-base)*amp>=0 for x in ends)
                assert delta==sorted(delta) and max(delta)<=abs(amp)
                ts=[next((i for i,a in enumerate(delta) if a>=j),n) for j in range(1,1+abs(amp))]
                assert all(sum(i>=t for t in ts)==v for i,v in enumerate(delta))
                cuts+=len(ts)
                count+=n
    H='+-+-+-+'
    S='++++---'
    m=21
    answers=[]
    for j in range(m):
        h=H*j+S+H*(m-j-1)+'+'
        v=''.join(str(int(play(h,{7*i+5})>=9)) for i in range(m))
        assert v=='0'*j+'1'*(m-j)
        answers.append(v)
    return dict(words=words,cuts=cuts,pulses=count,lower=answers)

def build(s,mask,pad=0):
    if s=='-':a,H,T,z='---','++++---','-------','++'
    else:a,H,T,z='++','---++++','+++++++','--+'
    return s*pad+a+''.join(T if v else H for v in mask)+z,len(a)+pad

def variant(s,m=8,r=3):
    k=1+7*(r-1)
    B=k*(4 if s=='-' else 3)
    rows={}
    truth={}
    for blocks in combinations(range(m),r):
        h,start=build(s,[j in blocks for j in range(m)],5)
        h0=word(h)
        if s=='+':h0=tuple(-v for v in h0)
        sig=profile(h0,16,10 if s=='-' else 6,B)
        bits=encode(sig,len(h),16,B)[0]
        assert sig==decode(bits,len(h),16,B)
        rows[blocks]=(h,sig)
        truth[blocks]=(tuple(play(h,z=i) for i in range(17)),h.count('+'),h[-1])
    assert len(set(truth.values()))==1
    dist=Counter()
    for u,v in combinations(rows,2):
        j=max(set(u)^set(v))
        loc={start+7*j+6}
        for a in u:
            if a>j:loc.update(range(start+7*a,start+7*a+7))
        assert len(loc)<=k
        y=[]
        for key in (u,v):
            h,sig=rows[key]
            assert all(h[i]==s for i in loc)
            x=play(h,loc)
            q=tuple((4 if s=='-' else 3) if i in loc else 0 for i in range(len(h)))
            ref=eval_profile(sig,q)
            assert x==(ref if s=='-' else 16-ref)
            y.append(x)
        assert sorted(y)==([6,10] if s=='-' else [8,11])
        dist[str(len(loc))]+=1
    assert sum(dist.values())==comb(comb(m,r),2)
    return dict(m=m,r=r,k=k,n=len(h),count=len(rows),pairs=sum(dist.values()),byBudget=dict(dist))

def prefix_query(sign,prefix,r,b):
    # No access to the hidden suffix of the message.
    intervals=[(0,1<<b) for _ in range(r)]
    for pos,bit in enumerate(prefix):
        u=pos//b
        lo,hi=intervals[u]
        cut=(lo+hi)//2
        intervals[u]=(cut,hi) if bit else (lo,cut)
    current=len(prefix)//b
    loc=set()
    start=3 if sign=='-' else 2
    for g,(lo,hi) in enumerate(intervals[:current+1]):
        j=(r-g-1)*(1<<b)+(lo+hi)//2
        if g==current:loc.add(start+7*j+6)
        else:
            assert hi-lo==1
            loc.update(range(start+7*j,start+7*j+7))
    return loc

def augmented(sign,r=2,b=5):
    count=0;types=Counter()
    tests={bits:prefix_query(sign,bits,r,b)
           for i in range(r*b) for bits in product((0,1),repeat=i)}
    for bits in product((0,1),repeat=r*b):
        blocks=[False]*(r<<b)
        for g in range(r):
            ix=sum(c*(1<<(b-1-i)) for i,c in enumerate(bits[g*b:g*b+b]))
            blocks[(r-1-g)*(1<<b)+ix]=True
        h,_=build(sign,blocks)
        for i,t in enumerate(bits):
            loc=tests[bits[:i]]
            assert len(loc)<=7*(r-1)+1 and all(h[j]==sign for j in loc)
            z=play(h,loc)
            assert int(z>=9 if sign=='+' else z<9)==t
            count+=1;types[str(z)]+=1
    return dict(r=r,b=b,bits=b*r,probes=count,n=len(h),byValue=dict(types))

def all_lengths():
    count=0
    # No neutral letters: saturating prefix then prepare 0->10.
    for n in range(25,60):
        m=(n-11)//7-1
        h0='-'*(n-8-7*(m+1))+'+++++--+'
        assert play(h0)==10
        for bs in product((P,Q),repeat=m):
            h=h0+''.join(bs)+P
            assert len(h)==n
            for j,b in enumerate(bs):
                i=len(h0)+j*7
                assert h[i]+h[i+5]=='-+'
                assert play(h,{i,i+5})==(8 if b==P else 11)
                count+=1
    return dict(nRange=[25,59],queries=count)

def audit():
    assert [play(t,{2,3}) for t in ('++--+--','++---+-')]==[8,11]
    return dict(single=single(),lower=[variant(s) for s in '-+'],
                augmented=[augmented(s) for s in '-+'],padding=all_lengths())
if __name__=='__main__':print(audit())
