"""Phase 6B Fr. Direct source automaton and exhaustive local checks, no random inputs.
Python 3.12. Run with assertions enabled. Physical head states carry one index only.
"""
import json
from itertools import combinations, product
from functools import lru_cache

assert __debug__
TOK = '<>[]u|abcd;LSR'
BIN = {t: format(i, '04b') for i,t in enumerate(TOK)}
DEC = {v:k for k,v in BIN.items()}
LEFT, RIGHT = '^', '$'
START, FINAL = ('init',0), ('done',0)
DIR = dict(L=-1,S=0,R=1)
def bitword(s):
    return ''.join(BIN[t] for t in s)

def instructions(h):
    """Only used to make the tapes, never accessed by the source transition function."""
    a = []
    for m in (0,1):
        a.extend((m,f,m,1) for f in 'FXY')
    a.extend([(1,'D',0,1),(0,'X',2,0)])
    for i in range(h):
        cur,ny,nb,back = (2+j*h+i for j in range(4))
        a.extend([(cur,'X',ny,1),(cur,'x'+str(i),nb,1)])
        for r,g in ((ny,'y'+str(i)),(nb,'Y')):
            a.append((r,'F',r,1))
            a.append((r,g,1,1) if i+1 == h else (r,g,back+1,-1))
        if i:
            a.extend([(back,'F',back,-1),(back,'X',cur,0)])
    return tuple(a)

def codes(h, R):
    word = []
    for i,j in sorted(R):
        word.append('a'*((-i)%h)+'b'*((-j)%h)+'c'+'a'*i+'b'*j)
    return ''.join(word)+'d'

def tape(h,features,a,b,u,v):
    assert 0 <= a < h and 0 <= b < h
    return '<'+''.join('['+'u'*p+'|'+'u'*a+'|'+(v if f in features else u)
                       +';'+'u'*b+'|'+'u'*t+'LSR'[d+1]+']'
                       for p,f,t,d in instructions(h))+'>'

@lru_cache(None)
def tmoves(h,q,t):
    """Exact transitions on token tape with one-cell moves, no semantic oracle."""
    m,i=q
    def one(n,j=i,d=1):
        return (((n,j),d),)
    if q==START:
        return one('at') if t==LEFT else ()
    if q==FINAL:
        return ()
    if t in (LEFT,RIGHT):
        return ((FINAL,0),) if (m,i,t)==('at',1,RIGHT) else ()
    if t not in BIN:
        return ()
    if m=='at':
        return one('seek') if t=='<' else ()
    if m=='seek':
        if t=='>': return ()
        return one('seek')+(one('eqi') if t=='[' else ())
    if m in ('eqi','eqb'):
        if t=='u' and i: return one(m,i-1)
        if t=='|' and not i: return one('loada' if m=='eqi' else 'loadd',0)
    if m=='loada':
        if t=='u' and i+1<h: return one(m,i+1)
        if t=='|': return one('A')
    if m in ('A','B'):
        if t in 'ab': return one(m,(i+int((m,t) in (('A','a'),('B','b'))))%h)
        if t=='c': return one(m)+(one('B',0) if m=='A' and not i else ())
        if t=='d' and m=='B': return one('A')
        if t==';' and m=='A': return one('eqb')
    if m=='loadd':
        if t=='u' and i+1<4*h+2: return one(m,i+1)
        if t in DIR: return one('close'+t)
    if m.startswith('close') and t==']':
        return one('rew'+m[-1],i,-1)
    if m.startswith('rew'):
        if t!='<': return one(m,i,-1)
        return one({'S':'at','L':'prev','R':'next'}[m[-1]],i,DIR[m[-1]])
    if m=='prev':
        return one('at',i,0) if t=='<' else one('prev',i,-1)
    if m=='next':
        return one('at' if t=='>' else 'next')
    return ()

def states(h):
    out={START,FINAL}
    for m in ('at','seek','eqi','loadd','prev','next','closeL','closeS','closeR','rewL','rewS','rewR'):
        out.update((m,i) for i in range(4*h+2))
    for m in ('loada','A','B','eqb'):
        out.update((m,i) for i in range(h))
    return out

@lru_cache(None)
def bmoves(h,state,t):
    """Physical 2NFA state = token state and bounded offset or partial token."""
    q,x=state
    if isinstance(x,int):
        if t not in '01': return ()
        return (((q,x-1 if x>1 else ''),-1),)
    if t in (LEFT,RIGHT):
        if x: return ()
        return tuple(((q1,''),d) for q1,d in tmoves(h,q,t))
    if t not in '01': return ()
    x+=t
    if len(x)<4:
        return (((q,x),1),)
    if x not in DEC: return ()
    return tuple(((q1,'' if d==1 else (2 if d==0 else 6)),1 if d==1 else -1)
                 for q1,d in tmoves(h,q,DEC[x]))

def accepted(h,word,physical=False):
    tr=bmoves if physical else tmoves
    init=(START,'') if physical else START
    end=(FINAL,'') if physical else FINAL
    s=LEFT+word+RIGHT
    todo=[(0,init)]
    seen=set()
    while todo:
        p,q=todo.pop()
        assert 0<=p<len(s)
        if q==end: return True
        if (p,q) in seen: continue
        seen.add((p,q))
        todo.extend((p+d,z) for z,d in tr(h,q,s[p]))
    return False

def compile_checks(h):
    S=states(h)
    count=0
    for q in S:
        for bits in map(''.join,product('01',repeat=4)):
            keep=tmoves(h,q,DEC[bits]) if bits in DEC else ()
            assert all(v in S for v,_ in keep)
            pos=5
            bitbuf='^0000'+bits+'0000$'
            todo=[(pos,(q,''),0)]
            got=[]
            while todo:
                p,(r,x),steps=todo.pop()
                if not x and steps:
                    assert (p-pos)%4==0
                    got.append((r,(p-pos)//4))
                    continue
                assert 0<=p<len(bitbuf) and steps<12
                for z,d in bmoves(h,(r,x),bitbuf[p]):
                    todo.append((p+d,z,steps+1))
            assert sorted(got)==sorted(keep)
            count+=1
    # all realizations use at most 1+2+4+8 partial buffers and six offsets
    return dict(parameter=h, abstract_entries=len(instructions(h)), token_states=len(S),
                physical_states_upper=21*len(S), token_decodings=count)

def subsets(items):
    t=tuple(items)
    return [frozenset(u) for i in range(len(t)+1) for u in combinations(t,i)]

def product_rel(R,S):
    return frozenset((i,k) for i,j in R for y,k in S if j==y)

def slot_action(h,s):
    out=set()
    for i in range(h):
        active={('A',i)}
        for t in s:
            active={z for q in active for z,d in tmoves(h,q,t) if d==1}
        assert all(q[0]=='A' for q in active)
        out.update((i,j) for _,j in active)
    return frozenset(out)

def relation_checks(h):
    rs=subsets(product(range(h),repeat=2))
    for r in rs:
        assert slot_action(h,codes(h,r))==r
    tested=0
    for r,s in product(rs if h<=2 else rs[::17],repeat=2):
        assert slot_action(h,codes(h,r)+codes(h,s))==product_rel(r,s)
        tested+=1
    assert slot_action(h,'')==frozenset((i,i) for i in range(h))
    return dict(parameter=h,all_relations=len(rs),two_factors=tested)

def tapes_check():
    checks=physical=0
    for h in (2,3):
        base=frozenset(range(h))
        sets=subsets(base)
        one=frozenset({(0,0)})
        for a,b,u,v in [(0,0,'d',''),(0,h-1,'',codes(h,{(0,h-1)})),
                         (h-1,0,'d',codes(h,{(h-1,0)})+codes(h,one))]:
            assert (a,b) not in slot_action(h,u) and (a,b) in slot_action(h,v)
            def cell(f): return tape(h,f,a,b,u,v)
            F=cell({'F'})
            D=cell({'D'})
            def block(A,B,g):
                return cell({'X'}|{'x'+str(i) for i in A})+F*g+cell({'Y'}|{'y'+str(i) for i in B})
            bad=block(set(),set(),0)
            good=block(base,base,0)
            for A,B in product(sets,repeat=2):
                w=block(A,B,(len(A)+len(B))%3)
                ok=A|B==base
                assert accepted(h,w)==ok
                checks+=1
                if h==2 and len(A)==len(B)==1:
                    assert accepted(h,bitword(w),True)==ok
                    physical+=1
            for v1,ok1 in [(good,True),(bad,False),(bad+good+bad,True)]:
                for v2,ok2 in [(good,True),(bad,False),(bad+good,True)]:
                    w=F+v1+D+v2+F
                    assert accepted(h,w)==(ok1 and ok2)
                    checks+=1
            assert not accepted(h,'') and not accepted(h,D+good)
            assert not accepted(h,good+D)
            assert accepted(h,good+bad)
            checks+=4
    return dict(tokens=checks,binary=physical)

def products_test():
    # Every binary relation on two ordinary points, and the extra isolated point z.
    h=2
    z=2
    rs=subsets(product(range(h),repeat=2))
    trials=0
    for a,b in product(range(h),repeat=2):
        left={(0,a),(0,z)}
        mid={(b,z),(z,a)}
        right={(b,0),(z,0)}
        for r,s in product(rs,repeat=2):
            p=left
            for f in (r|{(z,z)},mid,s|{(z,z)},right): p=product_rel(p,f)
            assert p==({(0,0)} if (a,b) in (r|s) else set())
            trials+=1
    return trials

if __name__=='__main__':
    print(json.dumps(dict(compiler=[compile_checks(h) for h in (2,3,5,11)],
                     codes=[relation_checks(h) for h in (2,3)],tapes=tapes_check(),
                     bracket_tests=products_test()),sort_keys=True,indent=2))
