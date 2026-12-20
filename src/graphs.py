"""Small exhaustive checks for the promised-query graph arguments."""
from itertools import combinations,product
from collections import defaultdict,deque
from math import comb

def graph(rows):
    # rows are partial dictionaries from query to value.
    G=[set() for _ in rows]
    for i,j in combinations(range(len(rows)),2):
        if any(rows[i][k]!=rows[j][k] for k in rows[i].keys()&rows[j].keys()):
            G[i].add(j);G[j].add(i)
    return G

def color(G,k,pre=None):
    c=dict(pre or {})
    if any(c.get(u)==a for v,a in c.items() for u in G[v]):return None
    def dfs():
        if len(c)==len(G):return tuple(c[i] for i in range(len(G)))
        options=[(len({c[j] for j in G[i] if j in c}),len(G[i]),i) for i in range(len(G)) if i not in c]
        n,_,i=max(options)
        if n>=k:return None
        forbidden={c[j] for j in G[i] if j in c}
        # Branch over existing colors and the first unused color.
        used=set(c.values())
        avail=set(range(k))-used
        for a in sorted((used | ({min(avail)} if avail else set()))-forbidden):
            c[i]=a
            result=dfs()
            if result is not None:return result
            del c[i]
        return None
    return dfs()

def shifts():
    out=[]
    for n in range(2,20):
        V=list(combinations(range(n),2))
        G=graph([{i:0,j:1} for i,j in V])
        assert all((b==c or d==a)==(j in G[i]) for i,(a,b) in enumerate(V)
                   for j,(c,d) in enumerate(V))
        assert not any(G[i]&G[j] for i in range(len(G)) for j in G[i])
        k=(n-1).bit_length()
        tags=sorted(range(1<<k),key=lambda t:-t.bit_count())[:n]
        C=[(tags[a]&~tags[b]).bit_length()-1 for a,b in V]
        assert min(C)>=0 and max(C)<k
        assert all(C[i]!=C[j] for i in range(len(G)) for j in G[i])
        if n<=9:
            assert color(G,k) is not None and color(G,k-1) is None
        out.append(dict(n=n,vertices=len(V),edges=sum(map(len,G))//2,
                         colors=k,bits=(k-1).bit_length(),alsoDSATUR=n<=9))
    return out

def graph_transfer():
    count=0
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for code in range(1<<len(pairs)):
            X=[set() for _ in range(n)]
            R=[{} for _ in range(n)]
            for k,(i,j) in enumerate(pairs):
                if (code>>k)&1:
                    X[i].add(j);X[j].add(i)
                    R[i][(i,j)]=0;R[j][(i,j)]=1
            assert X==graph(R)
            count+=1
    return count

def gadgets():
    vals={}
    for t in product(range(2),repeat=3):
        # Palette 0..3, literals 4..6, clause triangle 7..9
        adj=[set() for _ in range(10)]
        def connect(a,b):adj[a].add(b);adj[b].add(a)
        for u,v in combinations(range(4),2):connect(u,v)
        for u,v in combinations(range(7,10),2):connect(u,v)
        for i in range(3):
            connect(i+4,2);connect(i+4,3)
            connect(i+7,1);connect(i+7,i+4)
        c=color(adj,4,{i:q for i,q in enumerate((0,1,2,3)+t)})
        assert (c is not None)==any(t)
        vals[''.join(map(str,t))]=None if c is None else c[-3:]
    return vals

def switches():
    # Deterministic transitions on k configurations, stop at accept k-1.
    cases=0
    for k in range(2,6):
        for trans in product(range(-1,k),repeat=k-1):
            G=[set() for _ in range(2*k-1)]
            def add(a,b):G[a].add(b);G[b].add(a)
            add(0,k-1)
            for s,nxt in enumerate(trans):
                if nxt!=-1:add(s,k+s);add(k+s,nxt)
            s=0;seen=set()
            while s not in (-1,k-1) and s not in seen:
                seen.add(s);s=trans[s]
            assert (color(G,2) is None)==(s==k-1)
            cases+=1
    return cases

def amplify():
    tested={}
    for ell in (3,5,7,9):
        k=ell-1;n=k+5
        def embed(v):
            return tuple(v.index(i)+1 if i in v else 0 for i in range(n))
        count=0
        for w in combinations(range(n),k+1):
            a=embed(w[:-1]);b=embed(w[1:])
            assert all((x-y)%ell in (0,1,ell-1) for x,y in zip(a,b))
            assert sum(x!=y for x,y in zip(a,b))==ell
            count+=1
        tested[ell]=count
    return tested
def audit():
    return dict(shifts=shifts(),realized=graph_transfer(),truth=gadgets(),
                switchTests=switches(),oddProduct=amplify())
if __name__=='__main__':print(audit())
