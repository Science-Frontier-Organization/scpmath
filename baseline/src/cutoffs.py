"""One retrospective signed shock in a saturated accumulator.
Endpoint only, known index and known signed correction. A second correction
needs recomputation. The scanner stores neither symbols nor source text.
All positions are 1-based. Our test code is independent of the Node tree.
"""
from algebra import G,D,step,cap,run,vote,summary
from itertools import product,combinations
from collections import defaultdict
import random

class Index:
    def __init__(self,x=70,amp=20,grid=5):
        assert amp>0 and amp%grid==0 and x in range(20,101,grid)
        self.amp=amp;self.grid=grid;self.k=amp//grid
        self.x=x;self.n=0
        self.up=self.down=(None,)*self.k
    def _advance(self,old,room,loss):
        out=[]
        for j in range(self.k):
            r=j+loss//self.grid
            out.append(None if (j+1)*self.grid>room or r>=self.k else old[r] or self.n)
        return tuple(out)
    def push(self,d):
        assert d%self.grid==0
        self.n+=1
        raw=self.x+d
        self.x=cap(raw)
        self.up=self._advance(self.up,100-self.x,max(0,20-raw))
        self.down=self._advance(self.down,self.x-20,max(0,raw-100))
        return self
    def at(self,i,sign=1):
        assert 1<=i<=self.n and sign in (-1,1)
        row=self.up if sign>0 else self.down
        return self.x+sign*self.grid*sum(j is not None and i>=j for j in row)
    def key(self):return self.x,self.up,self.down

def build(h,x=70,amp=20):
    s=Index(x,amp)
    for a in h:s.push(D[a])
    return s

def reference(h,x,i,shock):
    for j,a in enumerate(h,1):
        x=cap(x+D[a]+(shock if j==i else 0))
    return x

def lower(m):
    # Same length, symbol counts, final map and sign of every candidate event.
    # At least m different single-neutralization answers as FUNCTIONS of i.
    H,S='+-+-+-+','++++---'
    out=[]
    for p in range(m):
        h=H*p+S+H*(m-1-p)+'+'
        assert summary(h)==(15,50,55)
        s=build(h)
        bits=[]
        for j in range(m):
            i=7*j+6
            assert h[i-1]=='-'
            v=s.at(i)
            assert v==reference(h,70,i,20)==(75 if j>=p else 55)
            bits.append(int(vote(v)))
        out.append(''.join(map(str,bits)))
    assert len(set(out))==m
    return out

def defeat():
    # Empirical search: even the map and both sign indices at 15 and 20,
    # with counts and last symbol, can coincide while two edits differ.
    for n in range(2,14):
        seen={}
        for h in map(''.join,product('+-',repeat=n)):
            key=(summary(h),h.count('+'),h[-1],build(h).key(),build(h,amp=15).key())
            for i,j in combinations(range(n),2):
                if h[i]!=h[j]:continue
                k=(key,i,j,h[i])
                r=run(h[:i]+h[i+1:j]+h[j+1:])
                if k in seen:
                    g,z=seen[k]
                    if vote(z)!=vote(r):
                        return dict(x=g,y=h,index1=[i+1,j+1],same=h[i],after=[z,r],
                            baseline=run(h),map=summary(h),indices=[key[-2],key[-1]])
                seen[k]=(h,r)
    raise AssertionError

# One known shock needs Theta(log n) bits. Two opposite neutralizations in
# a single query need Theta(n). This is a worst-case exact endpoint claim.
P='-+++-+-'
Q='-++-++-'
def pair_lower(m=9):
    assert summary(P)==(0,40,75) and summary(Q)==(0,40,80)
    index=None
    seen=set()
    count=tests=0
    for code in product([0,1],repeat=m):
        h=''.join((P,Q)[b] for b in code)+P
        assert summary(h)==(0,40,75)
        item=(build(h).key(),build(h,amp=15).key(),build(h,amp=30).key())
        if index is None:index=item
        assert index==item
        assert run(h)==70
        bits=[]
        for j,b in enumerate(code):
            i=7*j
            assert h[i]+h[i+5]=='-+'
            corrected=h[:i]+'0'+h[i+1:i+5]+'0'+h[i+6:]
            x=run(corrected)
            assert x==[60,75][b]
            bits.append(int(vote(x)))
            tests+=1
        seen.add(tuple(bits));count+=1
    assert len(seen)==count==2**m
    return dict(bits=m,words=count,queries=tests,length=7*(m+1),distinctCodes=len(seen),
                p=P,q=Q,commonSuffix=P,commonIndices=index)
def test():
    tests=histories=0
    for n in range(1,8):
        for h in map(''.join,product('+-0r',repeat=n)):
            histories+=1
            for amp in (15,20):
                s=build(h,amp=amp)
                assert s.x==run(h)
                for sign in (1,-1):
                    last=0
                    for i in range(1,n+1):
                        v=s.at(i,sign)
                        assert v==reference(h,70,i,sign*amp)
                        d=abs(v-s.x)
                        assert last<=d;last=d;tests+=1
    gen=random.Random(910042)
    extra=0
    for _ in range(800):
        n=gen.randrange(1,101)
        h=''.join(gen.choice('+-0r') for i in range(n))
        x=gen.choice(G)
        amp=gen.choice([5,10,15,20,25,30,35,45,60])
        s=build(h,x,amp)
        for sign in (1,-1):
            for i in range(1,n+1):
                assert s.at(i,sign)==reference(h,x,i,sign*amp)
                extra+=1
    # Step shrinking is needed. A monotone expansive map can amplify old shocks.
    # Here baseline x=40. A +5 at step one, followed by x -> 2x, reaches
    # 90 while the same +5 in the last pre-clamp argument reaches 85.
    return dict(words=histories,singleQueries=tests,randomWords=800,randomQueries=extra,
                lowerExample=lower(12),pairLower=pair_lower(),sameDirectionDefeat=defeat())

class SameSign:
    """Monotone shocks of *total* size <= budget. Reusable on the same baseline.
    Each loss step is kept explicitly. Over a lossless run only the LAST
    position of each potentially binding height is necessary. Prefixes before
    the last K loss steps cannot matter, where K=budget/grid.
    """
    def __init__(self,budget=40,sign=1,x=70,grid=5):
        assert sign in [-1,1] and budget>0 and budget%grid==0 and (x-20)%grid==0 and 80%grid==0
        self.b=budget;self.sign=sign;self.grid=grid;self.x=x;self.n=0
        self.parts=[[None,{}]]
    def push(self,d):
        assert d%self.grid==0
        self.n+=1
        v=self.x+d; self.x=cap(v)
        h,l=(100-self.x,max(0,20-v)) if self.sign==1 else (self.x-20,max(0,v-100))
        if l:
            self.parts.append([(self.n,h,l),{}])
            if len(self.parts)>self.b//self.grid:
                self.parts.pop(0)
        elif h<self.b:self.parts[-1][1][h]=self.n
        return self
    def query(self,edits):
        assert all(1<=i<=self.n and q>=0 for i,q in edits.items()) and sum(edits.values())<=self.b
        # Merge the saved constraints with query shocks in time order.
        data={}
        for bound,last in self.parts:
            if bound:
                t,h,l=bound;data[t]=(h,l)
            for h,t in last.items():data[t]=(h,0)
        start=self.parts[0][0][0] if self.parts[0][0] else 1
        q=0
        for i in sorted(set(data)|set(edits)):
            if i<start:continue
            h,l=data.get(i,(self.b,0))
            q=max(0,min(h,q+edits.get(i,0)-l))
        return self.x+self.sign*q

def same_sign():
    tests=0
    def check(h,index,edits):
        # Pre-clamp shocks, sizes are non-negative magnitudes.
        x=70
        for j,a in enumerate(h,1):x=cap(x+D[a]+index.sign*edits.get(j,0))
        assert x==index.query(edits)
    def index(h,sign,b=40):
        t=SameSign(b,sign)
        for a in h:t.push(D[a])
        return t
    for n in range(2,10):
        for h in map(''.join,product('+-',repeat=n)):
            for sign in [1,-1]:
                t=index(h,sign)
                for i,j in combinations(range(1,n+1),2):
                    check(h,t,{i:20,j:20});tests+=1
    gen=random.Random(20261220)
    samples=0
    for _ in range(750):
        h=''.join(gen.choice('+-0r') for i in range(gen.randrange(1,240)))
        b=gen.choice([5,10,15,30,40,60,80,100,140])
        for sign in [1,-1]:
            t=index(h,sign,b)
            for k in range(5):
                edits=defaultdict(int)
                for _ in range(gen.randrange(b//5+1)):
                    edits[gen.randint(1,len(h))]+=5
                check(h,t,dict(edits));samples+=1
    z=[index(h,1).query({3:20,4:20}) for h in ['++--+--','++---+-']]
    assert z==[60,75]
    return dict(exhaustive=tests,mixed=samples,fixedBudgetPair=z)
