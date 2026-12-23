"""Compile only the transitive imports of requested modules. Offline Lean 4.19 + Std."""
from pathlib import Path
import os,subprocess,hashlib,sys,json,re,shutil,time,tempfile,argparse
H=Path(__file__).resolve().parents[1]
S=H.parents[1]/'phase6'/'source'/'lean'
R=H/'lean'
def sha(b):return hashlib.sha256(b).hexdigest()
def clean_env(dest):
    env={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN_PATH','LEAN_SRC_PATH','LAKE_','PYTHON','VIRTUAL_ENV'))}
    env.update(LEAN_PATH=str(dest),LEAN_NUM_THREADS='2')
    return env
def resolve_exe(exe):
    p=shutil.which(exe)
    if p is None:raise RuntimeError(f"Lean executable not found: {exe}")
    return str(Path(p).resolve() if not Path(p).is_symlink() else Path(p).absolute())
def compile_set(exe,names,dest,cache=True,safe=False):
    assert __debug__, "Do not run with -O"
    dest=dest.resolve()
    env=clean_env(dest)
    exe=resolve_exe(exe)
    info=subprocess.check_output([exe,'--version'],encoding='utf8',env=env).strip()
    assert 'version 4.19.0,' in info,info
    dest.mkdir(exist_ok=True,parents=True)
    ref={n:h for h,n in (r.split('  ',1) for r in (S.parent.parent/'SHA256SUMS').read_text(encoding='utf8').splitlines())}
    overlap={p.stem for p in R.glob('*.lean')} & {p.stem for p in S.glob('*.lean')}
    if overlap:raise ValueError(f'Ambiguous module name {overlap}')
    done={};active=set()
    def build(n):
        if n in done:return done[n]['key']
        if n in active:raise ValueError(f'Import cycle involving {n}')
        active.add(n)
        p=R/(n+'.lean')
        if not p.is_file():p=S/(n+'.lean')
        data=p.read_bytes()
        if p.parent==S: assert ref['source/lean/'+p.name]==sha(data)
        s=data.decode("utf-8-sig")
        imports=re.findall(r'^import +(.+)$',s,re.M)
        assert imports and all(re.fullmatch('[a-zA-Z][a-zA-Z0-9_]*',i) for i in imports),(p,imports)
        deps=[i for i in imports if i!='Std']
        if safe:
            assert not cache
            assert not (dest/p.name).exists()
            (dest/p.name).write_bytes(data)
        key=sha((info+' '.join(build(i)for i in deps)).encode()+data)
        obj=dest/(n+'.olean')
        sig=dest/(n+'.key')
        log=dest/(n+'.log')
        def stamp():return key+' '+sha(obj.read_bytes())+' '+sha(log.read_bytes())
        if not(cache and obj.is_file() and log.is_file() and sig.is_file() and sig.read_text()==stamp()):
            r=subprocess.run([exe,'-o',str(obj),p.name],cwd=(dest if safe else p.parent),capture_output=True,env=env,encoding='utf8',timeout=1800)
            out=r.stdout+r.stderr
            log.write_text(out,encoding='utf8')
            if r.returncode or re.search('error:|sorryAx|declaration uses',out):
                print('FAILED',n,flush=True)
                print(out[:9500]);sys.exit(1)
            if 'warning:' in out: print('WARN',n,'\n'.join(l for l in out.splitlines() if 'warning:' in l)[:1600])
            print('Built',n,flush=True)
            sig.write_text(stamp())
        out=log.read_text(encoding='utf8')
        if safe:
            assert not re.search(r'\b(?:sorry|sorryAx|axiom|admit|native_decide|unsafe|partial|proof_wanted|extern)\b',s),n
            assert not re.search('warning:|error:|sorryAx|declaration uses|PANIC',out),n
            assert s.count('#print axioms')==out.count('depends on axioms:')+out.count('does not depend on any axioms'),n
        for a in re.findall(r'depends on axioms: \[([^\]]+)\]',out):
            assert set(a.split(', '))<={'propext','Classical.choice','Quot.sound'},(n,a)
        done[n]=dict(key=key,source=sha(data),imports=imports,base=p.parent==S,print_count=out.count('depends on axioms:')+out.count('does not depend on any axioms'))
        active.remove(n)
        return key
    for name in names:build(name)
    return dict(lean=info,modules=done)
if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument("lean")
    p.add_argument("names",nargs='+')
    p.add_argument('--fresh',action='store_true')
    a=p.parse_args()
    if a.fresh:
        with tempfile.TemporaryDirectory(prefix='p7b-') as tmp:
            d=compile_set(a.lean,a.names,Path(tmp),False,True)
            print(json.dumps(d,indent=1,sort_keys=True))
    else:
        d=compile_set(a.lean,a.names,H/'build')
        print(len(d['modules']),'modules checked.')
