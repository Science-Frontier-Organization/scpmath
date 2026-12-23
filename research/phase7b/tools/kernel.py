"""Re-elaborate in isolation, replay declaration groups and check all named theorems."""
import argparse, collections, json, re, subprocess, sys, tempfile
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from compile import H, R, S, clean_env, compile_set, resolve_exe, sha

AX = {'Classical.choice','propext','Quot.sound'}
DECL = re.compile(r"^\s*(?:@\[[^\]]+\]\s*)?(?:(private|protected)\s+)?(?:theorem|lemma)\s+([\w']+(?:\.[\w']+)*)(?=\s|$)")
ROOTS = ['Phase6B.Ports.all_lengths'] + ['Phase7B.' + k for k in ("""
twice transfer binary_coverage nonuniform_lower System.trace_iff
TapeMachine.Machine.compile TapeMachine.Machine.simulate Uniform.Program.exact_trace
Verifier.in_L Probe.single_probe Table.compiler Uniform.to_P
Probe.rescale Probe.memoize Uniform.add_constant Rates.strict_witness Rates.hierarchy
Rates.sublinear_gap Rates.plateau Rates.L_plateau Rates.examples Order.proper
Copy.representation Copy.failure_of_closure Copy.limited_vs_L Tests.cost_total Tests.time_lower
Results.main Results.requested Results.constant_value Results.comparison
""").split()]
DEFS = ['Phase7B.' + k for k in ("""
Language Proper cost repeated System.Bounded Family.Limited SmallWitness hard quota
Uniform.Program Uniform.Program.language Uniform.L Uniform.NL Uniform.Limited Uniform.RO
Uniform.RR Table.P TapeMachine.Class Rates.budget Rates.At
""").split()]

def dump(x):
    return json.dumps(x, ensure_ascii=False, indent=2, sort_keys=True) + '\n'

def discover(modules):
    written, plan = {}, []
    for m, data in modules.items():
        p=(S if data['base'] else R)/(m+'.lean')
        assert sha(p.read_bytes())==data['source']
        plan.append('("'+m+'",'+json.dumps(data['imports'])+')')
        stack=[]
        for i, line in enumerate(p.read_text(encoding='utf-8-sig').splitlines(),1):
            if line.startswith('namespace '):stack.append(line.split()[1])
            if line.startswith('end ') and stack and stack[-1]==line.split()[1]:stack.pop()
            match=DECL.match(line)
            if match:
                key='.'.join(stack+[match[2]])
                assert key not in written,key
                written[key]=dict(module=m, line=i, private=match[1]=='private')
            elif re.search(r'\b(?:theorem|lemma)\b', line):
                assert line.strip().startswith(('/-','XOR translation')), (m,i,line)
        assert not stack,(m,stack)
    assert set(ROOTS)<=written.keys(),set(ROOTS)-written.keys()
    return written,'['+',\n    '.join(plan)+']'

def query(exe, wd, modules, written, plan):
    def run(source):
        r=subprocess.run([exe,'--stdin'],cwd=wd,env=clean_env(wd),input=source,
                         capture_output=True,encoding='utf-8',timeout=3600)
        if r.returncode or r.stderr.strip() or re.search(r'warning:|error:|sorryAx|PANIC',r.stdout):
            raise RuntimeError((r.stderr+r.stdout[:2800]+'\n'+r.stdout[-2300:])[:6000])
        return r.stdout
    public=[k for k,v in written.items() if not v['private']]
    pre='import Phase7B\nset_option format.width 800\n'
    rows=run(pre+''.join('#print axioms '+k+'\n' for k in public)).splitlines()
    reported={}
    for key,line in zip(public,rows,strict=True):
        assert line.startswith("'"+key+"' "), (key,line)
        if 'does not depend on any axioms' in line:reported[key]=[]
        else:
            assert 'depends on axioms: [' in line,line
            reported[key]=sorted(line.split('[')[1].split(']')[0].split(', '))
        assert set(reported[key])<=AX,(key,reported[key])
    statements=run('import Phase7B\nset_option format.width 112\n'
                   +''.join('#print '+k+'\n' for k in DEFS)
                   +''.join('#check @'+k+'\n' for k in ROOTS))
    print('Checked public axiom reports, replaying module declarations at trust 0.',flush=True)
    inspector=(H/'tools'/'inspect.lean.in').read_text(encoding='utf8').replace('PLAN',plan)
    graph,replays={},{}
    for line in run(inspector).splitlines():
        r=json.loads(line)
        if 'replay' in r:
            m=r.pop('replay')
            assert m in modules and m not in replays and r['overlap']==r['absent']==0,(m,r)
            replays[m]=r['checked']
        else:
            k=r.pop('name')
            assert k not in graph and r['module'] in modules,(k,r)
            # Compiler-only unsafe code can contain generated external symbols.
            # A logical declaration, including an unused one, must never be an axiom.
            if r['axiom']:assert r['unsafe'] and not r['theorem'],(k,r)
            for typ in ['deps','axioms']:r[typ]=sorted(set(r[typ]))
            graph[k]=r
    assert replays.keys()==modules.keys()
    return graph,replays,reported,statements

def analyze(modules, written, graph, replays, reported):
    compiler={k for k,r in graph.items() if r['unsafe'] or r['partial']}
    safe=graph.keys()-compiler
    assert collections.Counter(graph[k]['module'] for k in safe)==replays
    missing={i for k in safe for i in graph[k]['deps'] if i not in safe}
    assert not missing,sorted(missing)[:15]
    for k in safe:
        assert not graph[k]['axiom'] and set(graph[k]['axioms'])<=AX,(k,graph[k])
    assert not any(graph[k]['theorem'] for k in compiler)
    kernel_names={}
    for key, row in written.items():
        kernel=key
        if row['private']:
            kernel,=[k for k in graph if k.endswith('.'+key) and graph[k]['module']==row['module']]
        z=graph[kernel]
        assert kernel in safe and z['theorem'] and z['module']==row['module'], (key,kernel,z)
        row['axioms']=z['axioms']
        if key in reported:assert z['axioms']==reported[key]
        kernel_names[kernel]=key
    # Every named proof is a boundary, all definitions and generated subproofs are transparent.
    def reach(start, direct):
        waiting,seen,names=[start],set(),set()
        for k in waiting:
            if k in seen:continue
            seen.add(k)
            if k in kernel_names:
                if k!=start or not direct:names.add(kernel_names[k])
                if direct and k!=start:continue
            waiting.extend(graph[k]['deps'])
        return sorted(names)
    for k,name in kernel_names.items():written[name]['uses']=reach(k,True)
    closures={k:reach(k,False) for k in ROOTS}
    for k,cl in closures.items():
        waiting,seen=[k],set()
        for name in waiting:
            if name not in seen:
                seen.add(name)
                waiting.extend(written[name]['uses'])
        assert sorted(seen)==cl
    assert 'Phase6B.Ports.all_lengths' in closures['Phase7B.Results.main']
    assert 'Phase7B.transfer' in closures['Phase7B.Results.main']
    assert 'Phase7B.Verifier.in_L' in closures['Phase7B.Results.requested']
    assert 'Phase7B.Uniform.to_P' in closures['Phase7B.Results.requested']
    assert all('Phase6B.Ports.all_lengths' not in closures['Phase7B.'+k] for k in
               ['transfer','Probe.single_probe','TapeMachine.Machine.simulate','Rates.plateau',
                'Uniform.add_constant','Copy.limited_vs_L','Order.proper'])
    used={k for cl in closures.values() for k in cl}
    out={}
    for m,d in modules.items():
        out[m]=dict(base=d['base'],imports=d['imports'],source=d['source'],
                    in_file_checks=d['print_count'],kernel_replayed=replays[m],
                    named=sum(i['module']==m for i in written.values()))
    totals=dict(modules=len(modules),inherited_modules=sum(x['base'] for x in out.values()),
                named=len(written),inherited_named=sum(out[x['module']]['base'] for x in written.values()),
                generated_or_explicit_theorems=sum(r['theorem'] for r in graph.values()),
                public=len(reported), private=len(written)-len(reported),
                selected_named_union=len(used),isolated_kernel_replay=len(safe),
                compiler_artifacts_excluded=len(compiler),
                excluded_codegen_axiom_infos=sum(graph[k]['axiom'] for k in compiler),
                in_file_checks=sum(v['in_file_checks'] for v in out.values()))
    return dict(modules=out,totals=totals,allowed_axioms=sorted(AX),format=1,
                named_axiom_counts=dict(collections.Counter(', '.join(r['axioms']) or 'none'
                                                           for r in written.values())),
                selected_closure_counts={k:len(cl) for k,cl in closures.items()}), dict(
                   written=written,named_closures=closures,
                   note="Uses are first named theorem dependencies through local definitions and generated proof helpers. Closures include the endpoint. Module boundaries and library constants are tracked separately.")

def perform(exe, wd, fresh=True):
    exe=resolve_exe(exe)
    build=compile_set(exe,['Phase7B'],wd,cache=not fresh,safe=fresh)
    modules=build['modules']
    assert {p.stem for p in R.glob('*.lean')}=={m for m,z in modules.items() if not z['base']}
    written,plan=discover(modules)
    print('Lean',build['lean'],len(modules),'modules,',len(written),'named proofs.',flush=True)
    graph,replays,reported,statements=query(exe,wd,modules,written,plan)
    summary,dep=analyze(modules,written,graph,replays,reported)
    print(dump(summary['totals']),flush=True)
    return {'lean.json':dump(summary),'dependencies.json':dump(dep),'statements.txt':statements}

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Do not run with -O")
    p=argparse.ArgumentParser()
    p.add_argument('--lean',default='lean')
    p.add_argument('--output',type=Path,help='Write reports to a new directory')
    p.add_argument('--incremental',action='store_true',help='For development only')
    a=p.parse_args()
    if a.incremental:result=perform(a.lean,H/'build',False)
    else:
        with tempfile.TemporaryDirectory(prefix='p7bk-') as temp:result=perform(a.lean,Path(temp))
    if a.output:
        a.output.mkdir(parents=True,exist_ok=False)
        for name,t in result.items():(a.output/name).write_bytes(t.encode('utf-8'))
