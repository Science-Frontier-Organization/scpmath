"""Check all literal theorem declarations, including attributes and private simp lemmas.
Build under Std, then inspect the compiled environment in a separate process.
"""
from __future__ import annotations
from collections import Counter
import argparse,hashlib,json,os,re,shutil,subprocess,sys,tempfile
from pathlib import Path

D=Path(__file__).resolve().parents[1]
DECL=re.compile(r"^\s*(?:@\[[^\]]+\]\s*)?(?:(private|protected)\s+)?(?:theorem|lemma)\s+([\w']+(?:\.[\w']+)*)(?=\s|$)")
ALLOWED={'propext','Classical.choice','Quot.sound'}
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())

VISITOR=r"""
open Lean in
run_cmd do
  let e ← getEnv
  let modules : List String := SOURCES
  let origin := fun (n : Name) => match e.getModuleIdxFor? n with
    | some k => e.header.moduleNames[k.toNat]!.toString
    | none => ""
  let isLocal := fun (n : Name) => modules.contains (origin n)
  for (n, d) in e.constants.toList do
    if isLocal n then
      let ty := d.type.getUsedConstants
      let val := match d.value? true with
        | some term => term.getUsedConstants
        | none => #[]
      let dep := ((ty ++ val).filter isLocal).toList.map Name.toString
      let ax ← Lean.collectAxioms n
      let r := Json.mkObj [("nm",toJson n.toString),("mod",toJson (origin n)),
        ("theorem",toJson d.isTheorem),("type",toJson ((ty.filter isLocal).toList.map Name.toString)),
        ("deps",toJson dep),("axioms",toJson (ax.toList.map Name.toString))]
      IO.println r.compress
"""
def main(lean,save_table=None):
    if not __debug__:raise ValueError('requires assertions')
    lean=str(Path(shutil.which(lean)).resolve())
    raw=read(D/'evidence/inventory.json')['inventory']
    legacy=raw['explicit']
    frozen=read(D/'SOURCE.json')['files']
    tw=read(D/'evidence/tw_clean.json')['files']['TWWindow.lean']
    paths={p.stem:p for root in (D/'source/lean',D/'formal') for p in root.glob('*.lean')}
    assert set(paths)==set(raw['modules'])|{'TWWindow'}
    env={k:v for k,v in os.environ.items() if not k.upper().startswith(
        ('PYTHON','VIRTUAL_ENV','LEAN_PATH','LEAN_SRC_PATH','LAKE_'))}
    env['LEAN_NUM_THREADS']='2'
    with tempfile.TemporaryDirectory(prefix='lg_',dir=D) as tmp:
        wd=Path(tmp)
        env['LEAN_PATH']=str(wd)
        def run(args,stdin=None):
            r=subprocess.run([lean,*args],cwd=wd,env=env,input=stdin,encoding='utf-8',capture_output=True,timeout=2400)
            if r.returncode or r.stderr.strip() or re.search(r'warning:|error:|sorryAx',r.stdout):
                raise RuntimeError((r.stderr+r.stdout)[:3700])
            return r.stdout
        version=run(['--version']).strip()
        assert 'version 4.19.0,' in version
        modules={}
        written={}
        def build(m):
            if m in modules:return
            p=paths[m]
            b=p.read_bytes()
            assert sha(b)==(tw['sha256'] if m=='TWWindow' else frozen['lean/'+p.name])
            src=b.decode('utf-8-sig')
            assert not re.search(r'\b(sorryAx|sorry|admit|axiom|native_decide|unsafe|proof_wanted)\b',src)
            imports=re.findall(r'^import (.+)$',src,re.M)
            assert imports
            for sub in imports:
                if sub!='Std':build(sub)
            stack=[]
            count=0
            for line,s in enumerate(src.splitlines(),1):
                if s.startswith('namespace '):stack.append(s.split()[1])
                if s.startswith('end ') and stack and stack[-1]==s.split()[1]:stack.pop()
                hit=DECL.match(s)
                if hit:
                    full='.'.join([*stack,hit[2]])
                    assert full not in written
                    written[full]=dict(module=m,line=line,private=hit[1]=='private',attribute=s.strip().startswith('@['))
                    count+=1
                elif re.search(r'\b(?:theorem|lemma)\b',s):
                    assert m in {'Shatter','Seeds'} and s.strip().startswith(('/-','XOR translation')),s
            assert not stack
            (wd/p.name).write_bytes(b)
            out=run(['-o',m+'.olean',p.name])
            assert out.count('depends on axioms')+out.count('does not depend')==src.count('#print axioms')
            modules[m]=dict(path=p.relative_to(D).as_posix(),imports=imports,sha256=sha(b),statements=count,
                            in_file_reports=src.count('#print axioms'))
        for m in sorted(paths):build(m)
        print('compiled',len(modules),'files, querying',len(written),'written theorems',file=sys.stderr,flush=True)
        inst=''.join('import '+m+'\n' for m in modules)
        query=inst+''.join('#print axioms '+k+'\n' for k,x in written.items() if not x['private'])
        outs=run(['--stdin'],query).splitlines()
        public={}
        for (key,x),s in zip(((k,z) for k,z in written.items() if not z['private']),outs,strict=True):
            assert s.startswith("'"+key+"' "),(key,s)
            if 'does not depend on any axioms' in s:public[key]=[]
            else:
                assert 'depends on axioms: [' in s
                public[key]=sorted(s.split('[')[1].split(']')[0].split(', '))
            assert set(public[key])<=ALLOWED
        stream=run(['--stdin'],'import Lean\n'+inst+VISITOR.replace('SOURCES',json.dumps(list(modules))))
        graph={}
        for line in stream.splitlines():
            r=json.loads(line)
            n=r.pop('nm')
            assert n not in graph and r['mod'] in modules
            for field in ['axioms','type','deps']:
                r[field]=sorted(set(r[field]))
            graph[n]=r
        missing={k for x in graph.values() for k in x['deps']}-graph.keys()
        print('module-index-only names',len(missing),file=sys.stderr,flush=True)
    if save_table is not None:
        import gzip
        buf=json.dumps(dict(graph=graph,written=written,public=public,modules=modules,version=version),
                     sort_keys=True,ensure_ascii=False).encode('utf8')
        with Path(save_table).open('xb') as h:
            h.write(gzip.compress(buf,mtime=0))
    return summarize(graph,written,public,modules,version)

def summarize(graph,written,public,modules,version):
    legacy=read(D/'evidence/inventory.json')['inventory']['explicit']
    missing={k for x in graph.values() for k in x['deps']}-graph.keys()
    aliases={}
    for key,info in written.items():
        actual=key
        if info['private']:
            actual,=[k for k in graph if k.endswith('.'+key) and graph[k]['mod']==info['module']]
        row=graph[actual]
        assert set(row['axioms'])<=ALLOWED,(actual,row['axioms'])
        assert row['theorem'] and row['mod']==info['module'],(key,actual,row['theorem'],row['mod'],info['module'])
        aliases[actual]=key
        info.update(kernel_name=actual,axioms=row['axioms'])
        if key in public:assert public[key]==row['axioms']
        if key in legacy:assert all(info[k]==v for k,v in legacy[key].items())
    assert set(legacy)<=written.keys()
    all_used=set()
    nonstandard={k:v['axioms'] for k,v in graph.items() if not set(v['axioms'])<=ALLOWED}
    def coverage(k):
        seen=set()
        q=[k]
        for name in q:
            if name not in seen:
                seen.add(name)
                if name in graph:q.extend(graph[name]['deps'])
        all_used.update(seen)
        return sorted(aliases[n] for n in seen if n in aliases)
    for info in written.values():
        info['named_closure']=coverage(info['kernel_name'])
    assert not any(graph[k]['theorem'] for k in nonstandard)
    assert not all_used.intersection(missing), sorted(all_used.intersection(missing))[:10]
    assert not all_used.intersection(nonstandard), sorted(all_used.intersection(nonstandard))[:5]
    cross={}
    for path in sorted((D/'source/audit').glob('*_dependencies.json')):
        prefix='Phase6B.Semantic.' if path.name=='semantic_dependencies.json' else 'Phase6B.'
        for root,prev in read(path)['named_theorem_coverage'].items():
            name=prefix+root
            old={prefix+t for t in prev}
            now=set(written[name]['named_closure'])
            previous_non_theorems={x for x in old if x in graph and not graph[x]['theorem']}
            assert (old-now)==previous_non_theorems,(name,old-now)
            if previous_non_theorems:
                assert previous_non_theorems=={'Phase6B.Displace.Short'}
                assert 'Phase6B.Displace.Short.sub' in now
            cross[path.stem+'/'+root]=dict(earlier=len(old),current=len(now),additional=sorted(now-old),
                previously_listed_as_theorem=sorted(previous_non_theorems))
    counts=Counter(' + '.join(i['axioms']) or 'none' for i in written.values())
    out=dict(local_constants_outside_allowed=nonstandard,missing_module_entries=sorted(missing),
             reached_missing_entries=sorted(all_used.intersection(missing)),
             outside_allowed_used_by_written_theorems=sorted(all_used.intersection(nonstandard)),
             constants_reached_by_written_theorems=len(all_used),lean=version,clean=True,modules=modules,explicit_count=len(written),public_queries=len(public),
             private_checks=sum(x['private'] for x in written.values()),axiom_sets=dict(counts),
             simple_line_inventory=len(legacy),additional_declarations=sorted(set(written)-legacy.keys()),
             compiled_local_declarations=len(graph),local_theorem_terms=sum(int(a['theorem']) for a in graph.values()),
             printed_in_source=sum(a['in_file_reports'] for a in modules.values()),prior_checks=cross,
             statements=written,graph=graph,
             note='The graph uses local modules, including private and generated constants. Edges use types and proof terms. Named closures include the endpoint. The Lean import is restricted to a separate read-only inspector.')
    return out

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lean',nargs='?',default='lean')
    ap.add_argument('--save-table',help='optional byte snapshot of the pre-analysis compiler table')
    a=ap.parse_args()
    print(json.dumps(main(a.lean,a.save_table),sort_keys=True,indent=2,ensure_ascii=False))
