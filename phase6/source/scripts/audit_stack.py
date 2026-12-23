"""Finite challenges for layered interval transfer, guard coding, and splicing.
The small graphs exercise the combinatorial lemmas rather than asymptotic constants.
"""
from collections import Counter
from itertools import product
from math import comb
from random import Random
import json

seed = 202612221331
rng = Random(seed)
st = Counter()


def transfer():
    # A two-stage superconcentrator with a freely usable middle layer.
    for w in (3,4,5):
        for mask in range(1 << (3*w)):
            sizes = [((mask >> (j*w)) & ((1<<w)-1)).bit_count() for j in range(3)]
            # All vertices of one layer have all preceding vertices as parents.
            b = sum(w-sizes[i] for i in range(2) if sizes[i+1])
            for r in range(1, w+1):
                if sizes[2] >= r and sizes[0] <= w-r:
                    assert b >= r
                st['segment_sets'] += 1
    # Check an adversarial noncomplete switch: identity edges then complete bipartite.
    for w in (3,4,5):
        full = (1<<w)-1
        for x, y, z in product(range(full+1), repeat=3):
            b = (y & ~x).bit_count() + (w-y.bit_count() if z else 0)
            assert b >= min(z.bit_count(), w-x.bit_count())
            st['noncomplete_sets'] += 1


def test_words():
    # Search minimal interval backwards, cutting recursively as in the proof.
    # Width 10, threshold 2, height 5. Every nonempty output set sees all inputs.
    w, r, H = 10, 2, 5
    for t in range(4000):
        n = rng.randrange(10, 1<<H)
        word = [H*w+i for i in range(w)] + [rng.randrange(-1, (H+1)*w) for _ in range(n-w)]
        rng.shuffle(word)
        def where(seq, layer):
            return {x for x in seq if x//w == layer}
        def witness(seq, i):
            assert i > 0 and len(where(seq,i)) >= 2*r
            seen = set()
            for j,x in enumerate(seq):
                if x//w == i:
                    seen.add(x)
                if len(seen) == r:
                    break
            left, right = seq[:j+1], seq[j+1:]
            assert len(where(right, i)) >= r
            for part in (left,right):
                if len(where(part,i-1)) < 2*r:
                    return part,i
            st['recursive_steps'] += 1
            return witness(min((left,right),key=len),i-1)
        seg,i = witness(word,H)
        assert len(where(seg,i)) >= r and w-len(where(seg,i-1)) >= w-3*r
        st['words'] += 1
    # Make recursion unavoidable at the first level and force a deeper descent.
    for H in range(2,9):
        r,w=2,4
        def rec(i,depth):
            if depth == 0:
                return [i*w+j for j in range(w)]
            return sum(([i*w+2*j]+rec(i-1,depth-1)+[i*w+2*j+1] for j in (0,1)), [])
        for dep in range(H):
            seq = rec(H,dep)
            if len(seq) < 2**H:
                part, which = witness(seq,H)
                assert which <= H-dep and len(where(part,which-1)) < 2*r
                st['deep_words'] += 1


def tables():
    for d in range(1,5):
        tuples = list(product(range(2), repeat=d))
        true_guard = []
        for actual in tuples:
            vec = [int(all(a == b for a,b in zip(s,actual))) for s in tuples]
            assert sum(vec)==1
            true_guard.append(vec.index(1))
        for f in range(1<<(1<<d)):
            # Fill both data cells for every tuple once, including unused cells.
            data = [(0, (f>>s)&1) for s in range(len(tuples))]
            for i,hit in enumerate(true_guard):
                assert data[hit][1] == ((f>>i)&1) and hit==i
                st['binary_evaluations'] += 1
            for s, pair in enumerate(data):
                for a,b in product(range(2),repeat=2):
                    assert (pair[a]==b) == ((b==0) if a==0 else ((f>>s)&1)==b)
                    st['binary_transitions'] += 1
    for d in range(1,5):
        tuples = list(product(range(3),repeat=d))
        for j in range(200):
            f = [rng.randrange(3) for s in tuples]
            addr = rng.randrange(len(tuples))
            a = tuples[addr]
            values = [0,0]
            for s,(arg,v) in enumerate(zip(tuples,f)):
                guard = int(arg == a)
                for bit in range(2):
                    cells = (0, (v>>bit)&1)
                    values[bit] |= cells[guard]<<bit
                    for b in (0,1):
                        options = [u for u in range(3) if ((u>>bit)&1)==b]
                        assert int(cells[1]==b)==sum(f[s]==u for u in options)
                        st['ternary_parallel'] += 1
                assert (s!=addr)==(guard==0)
            assert sum(values)==f[addr]
            st['ternary_evaluations'] += 1


def splices():
    # Two hidden predecessors, fixed outside output with both predecessors.
    # Simultaneously insert many true witnesses and all allowed zero probes.
    for k in (2,3):
        alphabet = list(range(1,k+1))
        choices = list(product(alphabet, repeat=2))
        cells = list(product(range(k+1),repeat=2))
        for mask in range(1<<(2*k)):
            marked = {(u,b) for u in range(2) for b in alphabet if mask>>(u*k+b-1)&1}
            members = [a for a in choices if all((u,a[u]) in marked for u in range(2))]
            if not members:
                continue
            partial = {}
            for member in members:
                for addr in cells:
                    if any(a!=b and (u,b) in marked for u,(a,b) in enumerate(zip(member,addr))):
                        continue
                    value = int(member==addr)
                    assert partial.get(addr,value)==value
                    partial[addr]=value
                    st['coexisting_answers'] += 1
            for context in members:
                assert partial[context]==1
                for segment in members:
                    wrong = {(u,b) for u,b in enumerate(segment) if b!=context[u]}
                    assert len(wrong)==sum(u!=v for u,v in zip(context,segment))
                    st['swaps'] += 1
    # Check all finite numeric entropy margins at powers used in the proof.
    for w in (64,128,256,1024,4096,8192):
        l = 61*w//64
        assert comb(w,l)*2**(w//2) <= 2**l
        assert sum(comb(l,i) for i in range(w//4096+1)) <= 2**(w//16)
        assert comb(w,l)*4**l*2**((2*w+4)//5)*8**((2*w+4095)//4096) <= 7**l
        st['numerical_margins'] += 1


if __name__=='__main__':
    transfer()
    test_words()
    tables()
    splices()
    print(json.dumps(dict(seed=seed, **st), indent=2, sort_keys=True))
