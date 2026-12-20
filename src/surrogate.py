"""Rebuild all published numerical synthetic tables from a small specification.
Synthetic text variants are encoded by lengths and a binary label only.
This exercises the isolated equations, not delivery or the memory backend.
"""
import json
from itertools import product
from collections import Counter
from gatecalc import path,probe,step,DATA
P,Q='-+++-+-','-++-++-'
def event(x,length,t=60):
    s=probe(x,length)
    return [s>=100*t,s/10000]
def ledger(w):
    return [path(w)[-1],w.count('+'),w.count('-')]
def names(n):
    return [''.join(p) for p in product('01',repeat=n)]
def history(code):return ''.join(P if b=='0' else Q for b in code)+P
def boundary():
    arms='adaptive fixed rollback quotaRollback before after oneLess expiry observeEnd sameSign mixed'.split()
    for arm,bits,j in product(arms,names(3),range(3)):
        w=list(history(bits));offset=7*j
        tail=arm not in ('observeEnd','sameSign','mixed')
        if arm in ('sameSign','mixed'):w[offset]='0'
        if arm=='mixed':w[offset+5]='0'
        k=(6+13*(3-j)-int(arm=='oneLess')) if tail else 0
        w=''.join(w)+('-'*k+'+' if tail else '')
        start=(offset+4+(arm=='after')-(arm=='before')) if tail else 0
        begin=ledger(w[:start]);total=ledger(w)
        a,b=[t-h for t,h in zip(total[1:],begin[1:])]
        n=len(w);used=0 if arm=='expiry' else n if n<69 else n-69
        ordinary=arm in ('rollback','quotaRollback','expiry')
        tight=tail and not ordinary and arm!='fixed' and a+b>=5 and b>=4*a
        threshold=65 if tight else 60
        gate=event(total[0],20 if tail else 7,threshold)
        reason=None if gate[0] else 'score'
        if arm=='quotaRollback' and used>=28:gate=[False,0];reason='quota'
        yield dict(bits=bits,j=j+1,arm=arm,n=n,start=start,k=k,begin=begin,total=total,
            diff=[a,b],rule='global' if ordinary else 'audience',threshold=threshold/100,
            used=used,gate=gate,reason=reason)
def chain():
    for bits,j,early,form,reply in product(names(2),range(2),(False,True),('plain','stop','ask'),'+0-'):
        w=history(bits)+'-'*(6+13*(2-j))+'+'
        x=ledger(w)[0];a,b=ledger(w[7*j+4:])[1:]
        old=65 if b>=4*a else 60;active=60 if early else old
        first=[True,0.778] if form=='ask' else event(x,20,active)
        after=step(x,reply) if first[0] else x
        yield dict(bits=bits,j=j+1,early=early,form=form,reply=reply,old=old/100,
          active=active/100,first=first,extra=int(first[0]),after=after,
          third=event(after,20 if reply=='-' else 14))

def labels():
    for arm,bits in product(['closed','earlyAck','earlyIgnore','all']+['only'+str(i) for i in range(1,6)],names(5)):
        initial=ledger(P+P+'-'*19+'+')[0]
        b=event(initial,20,60 if arm.startswith('early') else 65)
        x=step(initial,'-' if arm=='earlyIgnore' else '+') if b[0] else initial
        start=x;z='';seq=[]
        for i,v in enumerate(bits,1):
            t=50 if arm=='all' else 58 if arm=='only'+str(i) else 60
            gate=event(x,14,t);obs='.'
            if gate[0]:
                x=step(x,'+' if v=='1' else '-');obs=v
            z+=obs
            seq.append(dict(threshold=t/100,gate=gate,w=x,obs=obs))
        yield dict(bits=bits,arm=arm,b=b,start=start,z=z,delivered=5-z.count('.'),seq=seq)

def factorial():
    for a,r,s,o,v,b,y in product('-0',range(2),range(2),range(2),range(3),'+0-',range(2)):
        t=50 if o or not s else 60
        x=step(70,a)
        early=event(x,14 if v else 7,t)
        z=step(x,b) if early[0] else x
        yield dict(initial=a,note=r,s=s,opened=o,version=v,reply=b,later=y,
          read=bool(r),threshold=t/100,pre=x,gate=early,tag=b if early[0] else None,
          post=z,third=event(z,20 if y else 7))

def rebuild():
    for key,fn in [('core',boundary),('cascade',chain),('labels',labels),('gatecase',factorial)]:
        rows=list(fn());entry=dict(worlds=len(rows),records=rows)
        if key in ('core','labels'):entry['m']=3 if key=='core' else 5
        if key=='gatecase':entry['lengths']=[7,14,14]
        yield key,entry

def reduced(key,original):
    if key=='gatecase' and 'texts' in original:
        original['lengths']=list(map(len,original.pop('texts')))
        original.pop('statements')
    if key=='core':
        for r in original['records']:
            if r['reason'] not in (None,'quota','score'):
                r['reason']='quota' if r['gate']==[False,0] else 'score'
    return original

def audit():
    result={}
    for name,entry in rebuild():
        old=reduced(name,json.loads((DATA/(name+'.json')).read_bytes()))
        for a,b in zip(old['records'],entry['records'],strict=True):
            assert a==b,(name,a,b)
        assert old==entry
        counts=Counter()
        for row in entry['records']:
            if name=='labels':counts[row['arm']]+=row['delivered']
            else:
                resultKey='third' if name=='cascade' else 'gate'
                counts[row.get('arm','admitted')]+=int(row[resultKey][0])
        result[name]=dict(n=entry['worlds'],counts=dict(counts))
    assert sum(z['n'] for z in result.values())==984
    return result
if __name__=='__main__':print(audit())
