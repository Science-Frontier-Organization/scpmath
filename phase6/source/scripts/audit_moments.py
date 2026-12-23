"""Independent graph enumeration comparison, including compacted and tilted cases."""
from pathlib import Path
from itertools import product
from math import log
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from audit_decompression import words,skeleton
from moment_tree import make_engine
if not __debug__:
    raise SystemExit('enable assertions')


def check(k,n,p):
    obs={(c,q):[0]*(p+1) for c,q in product([True,False],[0,1,2,3])}
    for w in words(k,n):
        parents,_,opts,_=skeleton(k,w)
        for row in product(*opts.values()):
            ptr=dict(zip(opts,row))
            shape={0:()}
            for v,children in parents.items():
                shape[v]=tuple(shape[ptr.get(s,s)] for s in children)
            ok=len(set(shape.values()))==n+1
            def expand(tr,q):
                return q*sum(expand(u,q) for u in tr) if tr else 1
            for (c,q),r in obs.items():
                if c and not ok:
                    continue
                z=expand(shape[len(w)],q)
                for j in range(p+1):
                    r[j]+=z**j
    for (c,q),r in obs.items():
        calc=make_engine(k,c,q)
        assert calc(n,p)==r
        assert calc(0,p)==[1]*(p+1)
    return dict(arity=k,n=n,order=p,comparisons=len(obs)*(p+1),
                compacted=obs[True,1],relaxed=obs[False,1])


def larger(compact):
    calc=make_engine(2,compact)
    out=[]
    for n in (8,16,32,48,64):
        a,b,c=calc(n,2)
        assert a>0 and c*a>b*b
        out.append(dict(n=n,counts=[a,b,c],log_first_scaled=round((log(b)-log(a))/n**(1/3),6)))
    return out


if __name__=='__main__':
    print(json.dumps(dict(compare=[check(*x) for x in
        [(2,1,4),(2,3,5),(2,4,4),(2,5,4),(2,6,3),(3,3,4),(3,4,3),(4,3,4)]],
        large_compacted=larger(True),large_relaxed=larger(False)),indent=2,sort_keys=True))
