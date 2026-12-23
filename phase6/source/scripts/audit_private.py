"""Independent construction checks for Pp. Real widths, small dyadic heights.
The all-to-all links used here satisfy the disperser property exactly.
The finite arithmetic is tested separately from the asymptotic instances.
"""
from __future__ import annotations
import json
from array import array
from math import factorial
from random import Random

SEED = 202612221729
rng = Random(SEED)


def build(H: int, width: int):
    # Uncharged collector has node index zero. Every other label is assigned
    # permanently at creation. The chain can be evaluated before all copies.
    xs, ys = array("I",[0,0]), array("I",[0,0])
    as_right, before_one = bytearray(2),bytearray(2)
    block, groups = array("I",[0,0]),array("I",[0,0])
    weights = {}
    prev = 1
    constants = 0
    ports = []

    def cell(x, y, group=0):
        z = len(xs)
        assert 1 <= x < z and 1 <= y < z and (x!=y or x==1)
        # Every right argument except 1 occurs only once. For 1 the left
        # arguments differ. No large hash table of rule pairs is needed.
        if y==1:
            assert not before_one[x]
            before_one[x]=1
        else:
            assert not as_right[y]
            as_right[y]=1
        xs.append(x)
        ys.append(y)
        as_right.append(0)
        before_one.append(0)
        b,c=group or (0,0)
        block.append(b)
        groups.append(c)
        return z

    def tagged(v, g):
        nonlocal prev,constants
        prev = cell(prev,1)
        constants += 1
        return cell(v,prev,g)

    def reduce(inputs, g):
        assert inputs
        q = [tagged(v, g) for v in inputs]
        while len(q)>1:
            q = [cell(a,b,g) for a,b in zip(q[::2], q[1::2])] + (q[-1:] if len(q)%2 else [])
        return q[0]

    def network(h, idx, left):
        weights[idx] = h
        I = [reduce(left, (idx, len(ports)+j+1)) for j in range(width*h)]
        ports.extend(I)
        if h==1:
            pre = I
        else:
            ao = network(h//2, 2*idx, I)
            bo = network(h//2, 2*idx+1, I+ao)
            pre = I+bo
        O = [reduce(pre, (idx, len(ports)+j+1)) for j in range(width*h)]
        ports.extend(O)
        return O

    root = network(H, 1, [1])
    z = reduce(ports, 0)
    assert z == len(xs)-1
    assert len(weights)==2*H-1
    assert len(ports)==len(set(ports))==2*width*H*H.bit_length()
    assert all(groups[v]==j+1 for j,v in enumerate(ports))
    assert set(root) <= set(ports)
    # Check port-private reachability and necessity using a fresh backward sweep.
    seen = bytearray(z+1)
    seen[z]=1
    private_arcs = 0
    portset = set(ports)
    for x in range(z,1,-1):
        assert seen[x]
        for y in (xs[x],ys[x]):
            assert y < x
            seen[y]=1
            if groups[x] and groups[y]:
                assert y in portset or groups[x]==groups[y]
                private_arcs += 1
    assert sum(seen)==z
    for b,h in weights.items():
        assert block.count(b) <= 512*33284*h
    # One genuine successful evaluation. Insert freely chosen compatible
    # redundant tests, including tests with the default answer.
    trace = array("i")
    zero = 0
    for v in range(2,z+1):
        if v>2 and rng.randrange(3)==0:
            extra = rng.randrange(2,v)
            if rng.randrange(2):
                # A previous diagonal other than (1,1) always gives 1.
                trace.append(-extra)
                zero += 1
            else:
                trace.append(extra)
        trace.append(v)
    # The full suffix includes post-target reads in the sense of History.run_aux.
    tail = [(z,1,1),(1,1,2),(z,z,1)]
    assert not before_one[z] and xs[2]==ys[2]==1
    occupancy = dict.fromkeys(weights,0)
    need = set()
    ever = bytearray(z+1)
    peak = 0
    witness = None
    for x,y,a in reversed(tail):
        need.discard(a)
        need.update([x,y])
    before = {z}
    for step,address in enumerate(reversed(trace)):
        x,y,a=(xs[address],ys[address],address) if address>0 else (-address,-address,1)
        if a in need:
            need.remove(a)
            if block[a]:
                occupancy[block[a]] -= 1
        for t in (x,y):
            if t not in need:
                need.add(t)
                if block[t]:
                    occupancy[block[t]] += 1
            ever[t]=1
        if step<30 or step%100003==0:
            assert before-need <= {a}
            assert x in need and y in need
            assert sum(occupancy.values())==sum(bool(block[v]) for v in need)
        fee=sum(max(0,occupancy[i]-h//32) for i,h in weights.items())
        if witness is None and fee>=H:
            mask={i for i,h in weights.items() if occupancy[i]>h//32}
            size=sum(block.count(i) for i in mask)
            hot={x for x in need if block[x] in mask}
            k=max(H,size//(32*512*33284))
            assert H<=k<=len(hot) and size<=64*512*33284*k
            witness=step,k,size,len(hot)
        peak=max(peak,fee)
        if (step+1)<30 or (step+1)%100003==0:
            before=need.copy()
    assert need=={1} and all(ever[v] for v in root)
    assert peak>=H and witness
    return dict(H=H,width=width,ports=len(ports),order=z,constant_count=constants,
                private_arcs=private_arcs,peak=peak,first_mask=witness,
                default_queries=zero,walk=len(trace)+len(tail))


def arithmetic():
    trials=0
    for _ in range(240):
        n=rng.randrange(2,30)
        H=rng.randrange(1,n+1)
        D=2**rng.randrange(1,10)
        K=rng.randrange(1,7)
        h=n+max(D*n,4*D*K*H)+rng.randrange(7)
        def falling(k):
            a=1
            for i in range(k):
                a*=h-i
            return a
        def cost(k):
            return D**k*falling(n-k)*factorial(k)
        assert (4*K)**H * cost(H) <= falling(n)
        assert all(cost(k+1)<=cost(k) for k in range(H,n))
        trials += 1
    return trials


def masks():
    count=0
    for _ in range(500):
        h=2**rng.randrange(0,12)
        C=rng.randrange(1,9)
        w=[h//2**j for j in range(h.bit_length()) for _ in range(2**j)]
        live=[rng.randrange(x*C+1) for x in w]
        fee=sum(max(0,y-x//32) for x,y in zip(w,live))
        if fee<h:
            continue
        n=sum(x*C for x,y in zip(w,live) if y>x//32)
        d=sum(y for x,y in zip(w,live) if y>x//32)
        k=max(h,n//(32*C))
        assert h<=k<=d and n<=64*C*k
        count+=1
    return count


if __name__=="__main__":
    print(json.dumps(dict(seed=SEED,arithmetic=arithmetic(),masks=masks(),
        instances=[build(1,256),build(2,256),build(4,16),build(8,8)]),indent=2))
