"""C7. Check four elementary conflicts on an explicit row automaton.
A row is partial, here one test per position with values '.', '0', '1'.
Side symbols are ordinary finite input. NFA edges are (start, side, value, end).
"""
from itertools import product,combinations
from collections import deque,Counter,defaultdict
from random import Random
from math import ceil,log2


def split(a,b):
    return a!='.' and b!='.' and a!=b


class Rows:
    def __init__(self,s,edges,start=0,accept=None):
        self.s=s;self.E=list(edges)
        self.start=start;self.accept=set(accept if accept is not None else [s-1])
        self.adj=[defaultdict(list) for _ in range(s)]
        self.letters=sorted(set(x[1] for x in self.E))
        for p,a,h,q in self.E:self.adj[p][a].append((h,q))
        self.pre={};self.post={}
        for p in range(s):
            self.pre[p]=self.connect({start},{p})
            self.post[p]=self.connect({p},self.accept)
    def connect(self,beg,end):
        paths={v:[] for v in beg};q=deque(paths)
        while q:
            p=q.popleft()
            if p in end:return paths[p]
            for a in self.letters:
                for h,v in self.adj[p][a]:
                    if v not in paths:
                        paths[v]=paths[p]+[(a,h)]
                        q.append(v)
        return None
    def slots(self,tracks,conflict):
        start=tuple(x[0] for x in tracks)
        target=tuple(x[1] for x in tracks)
        b=(start,False)
        queue=deque([b]);paths={b:[]}
        while queue:
            cur,hit=queue.popleft()
            if cur==target and hit:
                seq=paths[cur,hit]
                rows=[''.join(d[i] for a,d in seq) for i in range(len(tracks))]
                pos=next(i for i,(h,t) in enumerate(zip(rows[conflict[0]],rows[conflict[1]])) if split(h,t))
                return ''.join(a for a,_ in seq),rows,pos
            for a in self.letters:
                for arr in product(*(self.adj[p][a] for p in cur)):
                    chars,tgt=zip(*arr)
                    test=hit or split(chars[conflict[0]],chars[conflict[1]])
                    if (tgt,test) in paths:continue
                    paths[tgt,test]=paths[cur,hit]+[(a,chars)]
                    queue.append((tgt,test))
        return None
    def classify(self):
        for k in ('I','II','III','IV'):
            count={'I':1,'II':2,'III':2,'IV':3}[k]
            for seq in product(range(self.s),repeat=count):
                p=seq[0];r=seq[-1]
                if self.pre[p] is None or self.post[r] is None:continue
                if len(set(seq))!=count:continue
                if k=='I':
                    trials=[(((p,p),(p,p)),(0,1))]
                elif k in ('II','III'):
                    ts=((p,p),(p,r),(r,r))
                    trials=[(ts,(0,2))] if k=='II' else [(ts,(0,1)),(ts,(1,2))]
                else:
                    q=seq[1];trials=[(((p,p),(p,q),(q,q),(q,r),(r,r)),(1,3))]
                for ts,cn in trials:
                    u=self.slots(ts,cn)
                    if u:
                        a,rows,j=u
                        return dict(kind=k,seq=seq,pre=self.pre[p],post=self.post[r],
                                    side=a,rows=rows,pos=j,conflict=cn)
        return dict(kind='V')
    def check(self,a,h):
        now={self.start}
        for x,y in zip(a,h):
            now={q for p in now for d,q in self.adj[p][x] if d==y}
        return bool(now & self.accept) and len(a)==len(h)
    def witness(self,t,m=6):
        cat=t['kind']
        if cat=='V':return 0,0
        v=t['rows'];i,j=t['conflict']
        x,y=v[i][t['pos']],v[j][t['pos']]
        assert split(x,y)
        side=''.join(z for z,_ in t['pre'])+t['side']*m+''.join(z for z,_ in t['post'])
        marks=[len(t['pre'])+k*len(t['side'])+t['pos'] for k in range(m)]
        patterns={}
        if cat=='I':
            for bits in product((0,1),repeat=m):
                patterns[bits]=bits
        elif cat in ('II','III'):
            for k in range(m):
                patterns[k]=(0,)*k+(1,)+(2,)*(m-k-1)
        else:
            for k,l in combinations(range(m),2):
                patterns[k,l]=(0,)*k+(1,)+(2,)*(l-k-1)+(3,)+(4,)*(m-l-1)
        words={}
        for key,pattern in patterns.items():
            h=''.join(c for _,c in t['pre'])+''.join(v[p] for p in pattern)+''.join(c for _,c in t['post'])
            assert self.check(side,h)
            words[key]=''.join(h[q] for q in marks)
        tests=0
        if cat=='I':
            for key,h in words.items():
                assert all(h[k]==(x,y)[d] for k,d in enumerate(key));tests+=m
        elif cat=='II':
            for u,l in combinations(range(m),2):
                if l-u>=2:
                    assert words[l][u+1]==x and words[u][u+1]==y;tests+=1
        elif cat=='III':
            for u,l in combinations(range(m),2):
                k=u if (i,j)==(0,1) else l
                assert split(words[u][k],words[l][k]);tests+=1
        else:
            for u,l in combinations(range(m),2):
                assert words[u,l][u]==x and words[u,l][l]==y;tests+=1
            for u,l,k in combinations(range(m),3):
                assert split(words[u,l][l],words[l,k][l]);tests+=1
        return len(words),tests


def loop(h):return (0,'x',h,0)
def nodelist():
    return {
        'index':Rows(1,[loop('0'),loop('1')]),
        'comparison':Rows(2,[loop('0'),(0,'x','.',1),(1,'x','1',1)]),
        'equality':Rows(2,[loop('0'),(0,'x','1',1),(1,'x','0',1)]),
        'shift':Rows(3,[(p,'x','.',p) for p in range(3)]+[(0,'x','0',1),(1,'x','1',2)]),
        'constant':Rows(2,[(0,'x',d,1) for d in '.01']+[(1,'x','.',1)]),
        'threeSteps':Rows(4,[(p,'x','.',p) for p in range(4)]+[(0,'x','0',1),(1,'x','.',2),(2,'x','1',3)]),
        'longerPair':Rows(3,[loop('0'),(0,'x','1',1),(1,'y','.',2),(2,'y','0',2)]),
        'disjointPeriodic':Rows(4,[(0,'x','0',1),(1,'y','0',0),(0,'z','.',2),(2,'x','1',3),(3,'y','1',2)]),
        'transientPair':Rows(3,[loop('.'),(0,'x','0',1),(1,'x','1',2),(2,'x','.',2)]),
        'hiddenShift':Rows(5,[loop('.'),(0,'x','.',1),(1,'x','0',2),(2,'x','.',2),(2,'x','1',3),(3,'x','.',4),(4,'x','.',4)]),
        'correlated':Rows(4,[loop('.'),(0,'x','0',1),(1,'y','.',2),(2,'x','0',3),(3,'y','0',2)]),
    }

def validate_shapes():
    # Entire idempotent-relation domain, not hand-picked automata.
    stats=Counter();examples={}
    for size in range(1,5):
        V=range(size)
        for mask in range(1<<(size*size)):
            adj=[{q for q in V if mask>>(i*size+q)&1} for i in V]
            if any({r for q in adj[i] for r in adj[q]}!=adj[i] for i in V):continue
            stats['idempotent']+=1
            rec=[p for p in V if p in adj[p]]
            equiv=lambda p,q:p in adj[q] and q in adj[p]
            classes=sorted({min(v for v in rec if equiv(u,v)) for u in rec})
            # Each sequence visits a linearly ordered chain of recurrent SCCs.
            def chain(pr):
                if pr:
                    yield pr
                for p in classes:
                    if not pr or (p in adj[pr[-1]] and p!=pr[-1]):
                        yield from chain(pr+[p])
            for P in chain([]):
                roles=[]
                for i,p in enumerate(P):
                    for v in V:
                        for w in adj[v]:
                            if equiv(v,p) and equiv(w,p):
                                roles.append((2*i,v,w))
                            if i+1<len(P) and v in adj[p] and P[i+1] in adj[w]:
                                roles.append((2*i+1,v,w))
                for u,v in product(roles,repeat=2):
                    j,a,b=u;k,x,y=v
                    if j>k or j==k and j%2:continue
                    t=P[j//2];r=P[(k+1)//2]
                    assert t in adj[t] and r in adj[r] and r in adj[t]
                    if j%2==k%2==0:
                        cat='I' if j==k else 'II'
                        ends=[(t,t),(r,r)]
                    elif j%2==0:
                        cat='III';ends=[(t,t),(t,r)]
                    elif k%2==0:
                        cat='III';ends=[(t,r),(r,r)]
                    else:
                        cat='IV';z=P[(j+1)//2]
                        assert z in adj[z] and t!=z!=r
                        ends=[(t,z),(z,r)]
                    assert all(c in adj[p] and q in adj[d] for (p,q),(_,c,d) in zip(ends,(u,v)))
                    stats[cat]+=1
                    examples[cat]=dict(states=size,mask=mask,classes=P,left=u,right=v,pumps=ends)
    return dict(counts=dict(stats),lastWitness=examples)


def covers():
    # Finite perfect patterns of roles for an ordered pair of moving slots.
    stats=[]
    for n in range(2,65):
        w=ceil(log2(n))
        colors=[[(i>>j)&1 for i in range(n)] for j in range(w)]
        colors+=[[1-c for c in row] for row in colors]
        valid=0
        for i,j in combinations(range(n),2):
            chosen=next(k for k,c in enumerate(colors) if c[i]==0 and c[j]==1)
            assert colors[chosen][i]==0 and colors[chosen][j]==1
            valid+=1
        stats.append(dict(n=n,colors=len(colors),pairs=valid))
    return stats


def audit():
    families=nodelist()
    expect=['I','II','III','IV','V','IV','V','V','V','IV','V']
    examples={};total=tests=0
    for (name,R),wanted in zip(families.items(),expect,strict=True):
        p=R.classify();assert p['kind']==wanted
        lines,t=R.witness(p,m=8)
        total+=lines;tests+=t
        examples[name]=dict(p,runs=lines,tests=t)
    stat=Counter()
    edges=list(product((0,1),'x','.01',(0,1)))
    for mask in range(1<<len(edges)):
        r=Rows(2,[e for i,e in enumerate(edges) if mask>>i&1])
        p=r.classify()
        stat[p['kind']]+=1
        lines,t=r.witness(p,m=4)
        total+=lines;tests+=t
    rng=Random(908912)
    rand=Counter()
    for _ in range(300):
        size=rng.randint(2,5)
        # Include sparse nondeterminism, public-letter dependence and delayed conflicts.
        e=[(i,a,rng.choice('.01'),j) for i,a,j in product(range(size),'xy',range(size))
           if rng.random()<1.35/size]
        r=Rows(size,e);p=r.classify()
        rand[p['kind']]+=1
        lines,t=r.witness(p,m=5);total+=lines;tests+=t
    return dict(examples=examples,exhaustive=dict(stat),random=dict(rand),runs=total,tests=tests,
                local=validate_shapes(),cover=covers())


if __name__=='__main__':
    v=audit()
    for name in ('exhaustive','random','runs','tests'):print(name,v[name])
    print(v['local']['counts'])
