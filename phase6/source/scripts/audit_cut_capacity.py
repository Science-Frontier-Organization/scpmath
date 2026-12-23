"""Small exhaustive and constructive checks for Ca. Uses no external SAT library."""
import itertools as it
import json

def cut(word,S):
    return {k:b for k,(b,c) in enumerate(word) if c in S}


def bad(u,v,I):
    return any(x!=y and a in I and b not in I for (x,a),(y,b) in zip(u,v))


def paircheck(family,sets):
    p=0
    for u,v in it.permutations(family,2):
        for I in sets:
            assert bad(u,v,I)
            diff=[i for i,((x,_),(y,_)) in enumerate(zip(u,v)) if x!=y]
            assert any((u[i][1] in I)!=(v[i][1] in I) for i in diff)
            p+=1
    return p


def recombine(n,p):
    assert p==3 and n==6
    # At phase i, word a puts its two-bit value in block (i+a) mod 3.
    family=[tuple(((a>>(j%2))&1,(j//2-a)%p) for j in range(n)) for a in range(p)]
    cuts = [set(I) for s in range(1,p) for I in it.combinations(range(p),s)]
    pairs=paircheck(family,cuts)
    clean=[]
    for order in it.product(range(p),repeat=p):
        parts=[cut(family[a],{i}) for i,a in enumerate(order)]
        single=[(x,b) for v in parts for x,b in v.items()]
        B=dict(single)
        if all(B[x]==b for x,b in single):
            assert len(B)==n
            clean.append((order,''.join(str(B[i]) for i in range(n))))
    assert any(len(set(row[0]))==3 for row in clean)
    assert all(len(set(row[0]))!=2 for row in clean)
    return dict(pairs=pairs,compatible=clean)


def block(u,v):
    return tuple(x for x in u)+tuple(x for x in v)


def finite_join():
    # Common type has one instance each of 0a,0b,1a,1b.
    # C checks a-vs-b movement with opposite bit. D checks the dual.
    V=list(it.permutations(it.product(range(2),range(2))))
    def flip(z):
        return tuple((c,b) for b,c in z)
    def group(z,dual):
        w=flip(z) if dual else z
        return tuple(b^c for b,c in w),sum((i+1)*b for i,(b,c) in enumerate(w))%2
    # A coarser grouping with same xor-pattern is already sufficient.
    def groups(dual):
        ans={}
        for z in V:
            key=group(z,dual)[0]
            ans.setdefault(key,[]).append(z)
        for gs in ans.values():
            paircheck([flip(z) if dual else z for z in gs],[{0},{1}])
        return list(ans.values())
    C,D=groups(False),groups(True)
    # change second labelling, using a coordinate permutation
    D=[[tuple(z[i] for i in (1,3,0,2)) for z in W] for W in D]
    src={z:k for k,W in enumerate(C) for z in W}
    dst={z:k for k,W in enumerate(D) for z in W}
    L=len(C)
    assert L==len(D) and len(src)==len(dst)==len(V)
    # Exhaust all one-block boundary permutations, count successful words length two.
    P=list(it.permutations(range(L)))
    best=[]
    total=0
    for a in P:
        buck={}
        for u,v in it.product(V,repeat=2):
            if a[dst[u]]!=src[v]:
                continue
            buck.setdefault((src[u],dst[v]),[]).append(block(u,v))
            total+=1
        W=max(buck.values(),key=len)
        if len(W)>len(best):
            best=W
    assert total*L==len(P)*len(V)**2
    assert len(best)*L**3>=len(V)**2
    tested=paircheck(best,[{0},{1}])
    tested+=paircheck([flip(z) for z in best],[{0},{1}])
    return dict(words=len(V),groups=L,boundaries=len(P),total=total,
                common_endpoints=len(best),pair_checks=tested)


def balanced_four():
    # For four single-bit segments distinguish all equal cuts from unbalanced ones.
    own=tuple((0,i) for i in range(4))
    other=tuple((int(i!=3),[1,2,0,3][i]) for i in range(4))
    cuts=[set(I) for I in it.combinations(range(4),2)]
    count=paircheck([own,other],cuts)
    assert not bad(own,other,{3})
    # Test every coordinate mixture, not just an expected mixture.
    for I in cuts:
        for w in it.product(range(2),repeat=4):
            assert len({tuple(int(c in I) if w[i] else x for i,(x,c) in enumerate(row))
                        for row in (own,other)})==2
    return dict(pair_checks=count,all_hybrids=len(cuts)*16)


if __name__=="__main__":
    print(json.dumps(dict(cut=balanced_four(),join=finite_join(),multi=recombine(6,3)),
                     sort_keys=True,indent=2))
