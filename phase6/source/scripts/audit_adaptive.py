"""Finite independent checks for ADAPTIVE.md. Logs are natural."""
from collections import Counter
from itertools import product, combinations, permutations
from pathlib import Path
from random import Random
from math import log, prod, sqrt
from fractions import Fraction
import json, runpy

def small():
    vals=list(product((0,1),repeat=3))
    D={x for x in vals if sum(x)<2}
    ans={}
    for mode in ('decision','exact'):
        patterns=[]
        for i in range(3):
            j,l=(a for a in range(3) if a!=i)
            patterns.append([ {i:0},{i:1,j:0,l:0} ] if mode=='decision' else
                            [{j:0,l:0},{i:0,j:1},{i:0,l:1}])
        arms=[]
        for arm in patterns:
            rows={x:[p for p in arm if all(x[i]==b for i,b in p.items())] for x in vals}
            assert sum(bool(r) for r in rows.values())==5
            assert all(any(p in rows[x] for x in D) for p in arm)
            arms.append(rows)
        mass=prod(sum(Fraction(1,2**len(p)) for p in arm) for arm in patterns)
        assert (mass<Fraction(1,4))==(mode=='decision')
        assert (Fraction(5,8)**3<Fraction(1,4))
        counts={}
        for x in vals:
            walks=list(product(*(a[x] for a in arms)))
            assert len(walks)==int(x in D)
            if walks:
                c=[sum(j in p for p in walks[0]) for j in range(3)]
                assert c==([2]*3 if mode=='exact' else [1+int(sum(x)-x[j]) for j in range(3)])
                counts[''.join(map(str,x))]=c
        ans[mode]=dict(mass=str(mass),counts=counts,intersection=len(D))
    return ans

def plane(q):
    pts=list(product(range(q),repeat=2))
    classes=[[{i for i,(a,b) in enumerate(pts) if test(a,b)==r}
             for r in range(q)] for test in
             [lambda a,b,m=m:(b-m*a)%q for m in range(q)]+[lambda a,b:a]]
    assert all(len(L)==q for A in classes for L in A)
    assert all(sum({i,j}<=L for A in classes for L in A)==1 for i,j in combinations(range(q*q),2))
    mass=Fraction(1)
    for d,A in enumerate(classes):
        used=Counter()
        for m in range(q*q):
            selected=[(r,t) for r,L in enumerate(A) if m in L for t in
                      (sorted(L) if d==0 else [None]) if t in (None,m)]
            assert len(selected)==1
            used[selected[0]]+=1
        mass*=Fraction(len(used),2**(q*q-q+int(d==0)))
    for m in range(q*q):
        sets=[next(L for L in A if m in L) for A in classes]
        assert all(sum(i not in L for L in sets)+int(i==m)==(1 if i==m else q) for i in range(q*q))
    ratio=mass/Fraction(q*q,2**(q*q))**q
    assert ratio==Fraction(2**(q-1),q**(q-2))<1
    return str(ratio)

def trials(seed):
    g=Random(seed)
    def pmf(weight,action):
        p=Counter()
        for x,w in weight.items():p[action(x)]+=w
        return p
    def kl(p,q):
        return sum(w*log(w/q[a]) for a,w in p.items() if w>0)
    def entropy(p):
        return sum(-w*log(w) for w in p.values() if w>0)
    tested=0
    for n in range(1,7):
        space=list(product((0,1),repeat=n))
        for _ in range(45):
            def randpair():
                r=g.randint(1,9)/10
                return (r,1-r)
            p=[randpair() for _ in range(n)]
            D=g.sample(space,g.randint(1,len(space)))
            mu={x:prod(p[j][x[j]] for j in range(n)) for x in D}
            mass=sum(mu.values())
            nu={x:w/mass for x,w in mu.items()}
            Delta=-log(mass)
            a=g.randint(1,5)
            labs=[{x:tuple((j,x[j]) for j in range(n) if g.randrange(3)) for x in D} for i in range(a)]
            S=[{x:dict(l[x]) for x in D} for l in labs]
            c={x:tuple(sum(j in s[x] for s in S) for j in range(n)) for x in D}
            k=max(1,max(max(row) for row in c.values()))
            lhs=slack=0.
            for lab in labs:
                freqs=pmf(nu,lab.get)
                ambient={u:prod(p[j][b] for j,b in u) for u in freqs}
                W=sum(ambient.values())
                lhs+=log(W)
                slack+=kl(freqs,{u:v/W for u,v in ambient.items()})
            for adaptive in (False,True):
                # Build common histories independently by recursive splitting.
                E=R=R2=info=extra=0.
                work=[(tuple(range(n)),nu)]
                while work:
                    remaining,wt=work.pop()
                    if not remaining:continue
                    j=g.choice(remaining) if adaptive else remaining[0]
                    total=sum(wt.values())
                    local={x:m/total for x,m in wt.items()}
                    q=pmf(local,lambda x:x[j])
                    for x,w in wt.items():
                        z=k-c[x][j]
                        E+=w*z*log(p[j][x[j]]/q[x[j]])
                        R+=w*z
                        R2+=w*z*z
                    for i,lab in enumerate(labs+[c]):
                        by={}
                        for x,w in wt.items():
                            u=lab[x] if i<a else lab[x][j]
                            if i<a and j in S[i][x]:continue
                            by.setdefault(u,Counter())[x[j]]+=w
                        for r in by.values():
                            wt0=sum(r.values())
                            inc=wt0*kl({b:w/wt0 for b,w in r.items()},q)
                            if i==a:info+=inc
                            else:extra+=inc
                    for b in q:
                        work.append((tuple(h for h in remaining if h!=j),{x:w for x,w in wt.items() if x[j]==b}))
                assert abs(lhs+k*Delta+E-slack-extra)<1e-9
                assert E<=min(sqrt(max(0,2*Delta*R2)),R*log(n*k/R) if R else 0,k*info)+1e-9
                assert info<=entropy(pmf(nu,c.get))+1e-9
                tested+=1
    return tested

if __name__=='__main__':
    s=runpy.run_path(str(Path(__file__).with_name('bkr_search.py')))
    checks=[s['check'](n,3,s['cube_reps'](n)) for n in (2,3)]
    assert 'A' not in checks[0] and checks[1]['D']==23
    seed=202612222138
    print(json.dumps(dict(small=small(),plane={q:plane(q) for q in (5,7,11)},search=checks,
                          seed=seed,identity_tests=trials(seed)),sort_keys=True,indent=2))
