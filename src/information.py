"""Automatic representative pairs and growth of the largest side-information fibre."""
from itertools import product
from collections import deque,defaultdict
from math import comb,log2

AL='01'
PAIR=tuple(product(AL,repeat=2))

class DFA:
    def __init__(self,letters,start,step,ok):
        self.letters=letters
        self.d=[]
        self.f=set()
        states=[start]
        idx={start:0}
        for s in states:
            row={}
            for a in letters:
                z=step(s,a)
                if z not in idx:idx[z]=len(states);states.append(z)
                row[a]=idx[z]
            self.d.append(row)
            if ok(s):self.f.add(idx[s])
        self.reduce()
    def reduce(self):
        colors=[int(i in self.f) for i in range(len(self.d))]
        while True:
            group={}
            new=[]
            for i,row in enumerate(self.d):
                key=(colors[i],tuple(colors[row[a]] for a in self.letters))
                new.append(group.setdefault(key,len(group)))
            if colors==new:break
            colors=new
        rows=[None]*len(set(colors))
        for i,r in enumerate(self.d):rows[colors[i]]={a:colors[j] for a,j in r.items()}
        self.f={colors[i] for i in self.f}
        self.d=rows
    def test(self,v):
        s=0
        for a in v:s=self.d[s][a]
        return s in self.f

def eq(machine):
    """Words considered equivalent for the COMPLETE table, including validity
    if it is an output symbol. Marker . or ?. No validity oracle for partial use."""
    initial,T,O=machine
    def step(c,a):
        x,y=a
        return frozenset((T(s,x,m),T(t,y,m)) for s,t in c for m in '.?')
    return DFA(PAIR,frozenset({(initial,initial)}),step,lambda c:all(O(s)==O(t) for s,t in c))

def conjunction(E,F):
    return DFA(PAIR,(0,0),lambda s,a:(E.d[s[0]][a],F.d[s[1]][a]),
               lambda s:s[0] in E.f and s[1] in F.f)

def reps(D):
    def step(c,a):
        # Guess a lexicographically smaller equivalent word (first track).
        return frozenset((D.d[s][b,a],small or b<a) for s,small in c for b in AL if small or b<=a)
    return DFA(AL,frozenset({(0,False)}),step,lambda c:not any(s in D.f and b for s,b in c))

def pair(E,F):
    A=reps(E)
    B=reps(conjunction(E,F))
    def step(s,xy):
        a,b,e=s;x,y=xy
        return A.d[a][x], B.d[b][y], E.d[e][xy]
    return DFA(PAIR,(0,0,0),step,lambda s:s[0] in A.f and s[1] in B.f and s[2] in E.f)

def classify(D):
    keep=set(D.f)
    while True:
        more=keep|{i for i,row in enumerate(D.d) if any(j in keep for j in row.values())}
        if more==keep:break
        keep=more
    def options(s,a):
        return [(b,D.d[s][a,b]) for b in AL if D.d[s][a,b] in keep]
    def twin(p):
        q=deque([(p,p,False,'','','')])
        seen=set()
        while q:
            u,v,d,w,x,y=q.popleft()
            if (u,v,d) in seen:continue
            if u==v==p and d:return (p,w,x,y)
            seen.add((u,v,d))
            for a in AL:
                for (b,i),(c,j) in product(options(u,a),options(v,a)):
                    q.append((i,j,d or b!=c,w+a,x+b,y+c))
        return None
    def ida(p,q):
        todo=deque([((p,p,q),'')])
        seen=set()
        while todo:
            v,w=todo.popleft()
            if v in seen:continue
            if v==(p,q,q):return (p,q,w)
            seen.add(v)
            for a in AL:
                for nxt in product(*[[j for b,j in options(s,a)] for s in v]):
                    todo.append((nxt,w+a))
        return None
    for p in sorted(keep):
        t=twin(p)
        if t:return 'linear',t
    for p,q in product(sorted(keep),repeat=2):
        if p!=q:
            t=ida(p,q)
            if t:return 'log',t
    return 'bounded',None

def fiber(D,n):
    best=0
    for a in product(AL,repeat=n):
        c={0:1}
        for u in a:
            h=defaultdict(int)
            for s,w in c.items():
                for b in AL:h[D.d[s][u,b]]+=w
            c=h
        best=max(best,sum(v for s,v in c.items() if s in D.f))
    return best

def ex(name):
    def func(s,x,m):
        if name=='parity':return s^int(x)
        if name=='last':
            if x=='1':return int(m=='?')
            return s
        if name=='index':return int(x) if m=='?' else s
        return 0
    if name=='odd':
        def odd(s,x,m):
            return (1-s[0],int(x) if m=='?' and not s[0] else s[1])
        return (0,0),odd,lambda s:s[1]
    return 0,func,lambda s:s

def covering(m,rad):
    """Small exact validation of the randomized upper bound. Greedy Hamming
    covering + public random mask and permutation (summed by symmetry)."""
    assert 0<=rad<m/2
    size=1<<m
    balls=[sum(1<<j for j in range(size) if (i^j).bit_count()<=rad) for i in range(size)]
    codes=[];todo=(1<<size)-1
    while todo:
        b=max(range(size),key=lambda i:(balls[i]&todo).bit_count())
        todo&=~balls[b]
        codes.append(b)
    d=[min((x^c).bit_count() for c in codes) for x in range(size)]
    vol=sum(comb(m,i) for i in range(rad+1))
    assert max(d)<=rad and size<=len(codes)*vol
    return dict(m=m,radius=rad,volume=vol,centers=len(codes),bits=(len(codes)-1).bit_length(),
                errorNumerator=sum(d),errorDenominator=m*size,publicWorstError=sum(d)/(m*size))

def audit():
    out={}
    for a,b,kind,expected in [
            ('index','last','bounded',lambda n:1),
            ('none','parity','bounded',lambda n:2),
            ('none','last','log',lambda n:n+1),
            ('odd','index','linear',lambda n:1<<(n//2)),
            ('none','index','linear',lambda n:1<<n)]:
        E=eq(ex(a));F=eq(ex(b))
        R=pair(E,F)
        status,witness=classify(R)
        v=[fiber(R,n) for n in range(1,12)]
        assert status==kind and v==[expected(n) for n in range(1,12)]
        out[b+'|'+a]=dict(type=status,states=len(R.d),double_or_IDA=witness,largestFibres=v)
    return dict(tables=out,covers=[covering(8,1),covering(8,2),covering(10,2)])
if __name__=='__main__':print(audit())
