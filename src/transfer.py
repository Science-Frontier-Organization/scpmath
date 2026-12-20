"""Independent finite tests inspired by public manuscript techniques.
No code, private material, or assumptions from those manuscripts imported.
"""
from itertools import product,combinations,combinations_with_replacement
from fractions import Fraction as F
from collections import defaultdict,Counter
from pathlib import Path
import json

def bit(R,i,j):return (R>>(2*i+j))&1
def rel(A,B):
    return sum(int(any(bit(A,i,k) and bit(B,k,j) for k in (0,1)))<<(2*i+j)
            for i,j in product((0,1),repeat=2))

def context():
    n=0
    for left,right in product(range(16),repeat=2):
        R=rel(left,right)
        for i,j in product((0,1), repeat=2):
            x,y=1<<(3*i),1<<(3*j)
            status=bool(rel(rel(x,R),y))
            assert status==bool(bit(R,i,j))
            n+=1
    assert len({(bit(R,0,0),bit(R,1,1)) for R in range(16)})==4
    return dict(entryTests=n,allTwoPointRelations=16,diagonalOnly=4)

def lin(M,x):
    return ((M&x).bit_count()&1)|(((((M>>2)&x).bit_count())&1)<<1)
def affine():
    checked=0
    for m1,m2,c1,c2,x in product(range(16),range(16),range(4),range(4),range(4)):
        def T(y):return lin(m2,lin(m1,y)^c1)^c2
        assert T(x)^T(0)==lin(m2,lin(m1,x))
        checked+=1
    def add(x,c):return min(16,max(0,x+c))
    # The same linear part no longer gives the same difference after clipping.
    assert add(15,3)-add(0,3)==13!=add(15,0)-add(0,0)
    return dict(affineCases=checked,shiftThreeDifference=13,shiftZeroDifference=15)

def collision(weight):
    s=sum(weight)
    d=1-sum((F(x,s))**2 for x in weight)
    e=1-F(max(weight),s)
    assert d/2<=e<=d
    return d,e

def replicas():
    tests=0
    for n in range(2,7):
        for w in combinations_with_replacement(range(1,6),n):
            collision(w);tests+=1
    data=json.loads((Path(__file__).resolve().parents[1]/'data'/'labels.json').read_text(encoding='utf8'))
    fibres=defaultdict(lambda:defaultdict(list))
    for x in data['records']:fibres[x['arm']][x['z']].append(x['bits'])
    ans={}
    for arm,Z in fibres.items():
        out={}
        for j in range(-1,5):
            err=F(0);d=F(0)
            for ys in Z.values():
                a,b=collision(Counter(y if j<0 else y[j] for y in ys).values())
                err+=F(len(ys),32)*b;d+=F(len(ys),32)*a
            out['all' if j<0 else str(j+1)]={'disagreement':str(d),'bayesError':str(err)}
        ans[arm]=out
    return dict(nonUniformChecks=tests,empiricalReplayUnderUniformPrior=ans)

def sensitivity():
    # Query indexed by i returns bit i. Compare with all queries asking parity.
    n=8
    def flip(x,i):return x^(1<<i)
    ans={}
    for name,f in {'parity':lambda x,k:x.bit_count()%2,
                   'index':lambda x,k:(x>>k)&1}.items():
        sensitivities={sum(f(x,k)!=f(flip(x,i),k) for i in range(n))
                       for x in range(1<<n) for k in range(n)}
        tables=len({tuple(f(x,k) for k in range(n)) for x in range(1<<n)})
        ans[name]=dict(sensitivities=sorted(sensitivities),answerTables=tables)
    assert ans['index']['answerTables']==256 and ans['parity']['answerTables']==2
    return ans
def audit():
    return dict(context=context(),affine=affine(),posterior=replicas(),sensitivity=sensitivity())
if __name__=='__main__':
    r=audit()
    print(r['context'],r['affine'],r['sensitivity'])
    for k,v in r['posterior']['empiricalReplayUnderUniformPrior'].items():print(k,v['all'],v['5'])
