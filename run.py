"""Reproduce the public mathematical results offline. Use Python 3.12.
All inputs are synthetic. Only --export writes to a new directory.
Use --all-phases for the baseline, main experiments, Phase 6 and frozen Phase 7B.
Without it, existing invocations keep their scope through Phase 5.
"""
from pathlib import Path
import argparse, hashlib, importlib, json, subprocess, sys, time
sys.dont_write_bytecode=True
if not __debug__: raise SystemExit('Assertions must be enabled')
ROOT=Path(__file__).resolve().parent
DATA=ROOT/'data'
sys.path.insert(0,str(ROOT/'src'))
MODULES=('replicate','exact','shocks','blocks','contract','information','monoid',
        'graphs','spectrum','evidence','decision','gating','flows','dose','poset',
        'release','burst','erasure','residue','spacing','transfer',
        'width','anchors','typelevels','budget','zigzag','trialcost','costcurve',
        'adaptive','layers','patience','noisy','assignment','recur','slopes','analytic',
        'tailrisk','retry','arrivals','capacity','order','onepoint','intervals',
        'latency','weibull','deadline','stages','gatecalc','surrogate',
        'opportunity','ownership','paths','levels','maxchain','sampling','segments','selection','reopen','jointaudit','mediation','adjacent','missingpath','protocol','background','dense','densecheck','hybrid','strahler','bounded_witness','trichotomy')
FIXTURES={'core':264,'cascade':144,'labels':288,'gatecase':288}

def read(p):return json.loads(p.read_text(encoding='utf8'))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def canonical(o):
    # Convert tuples and numeric dictionary keys to the JSON data model.
    o=json.loads(json.dumps(o,allow_nan=False))
    return (json.dumps(o,ensure_ascii=False,allow_nan=False,sort_keys=True,
                       separators=(',',':'))+'\n').encode('utf8')
def manifest(path):
    lines=(path/'SHA256SUMS').read_text(encoding='utf8').splitlines()
    seen=set()
    for row in lines:
        digest,name=row.split('  ',1)
        item=(path/name).resolve()
        assert path.resolve() in item.parents and item not in seen,name
        seen.add(item)
        assert sha(item)==digest,name+' digest mismatch'
    assert seen
    print('Verified',len(seen),'SHA-256 records in',path.name,flush=True)
    return len(seen)
def meta():
    z=read(DATA/'catalogue.json')
    papers=read(DATA/'papers.json')
    assert z['rev']=='25d68c071b4859f800ddbe07a3d51f37830104d2'
    cases=z['papers']
    assert len(cases)==756 and len({x['family'] for x in cases})==381
    wanted={v['line']:v for v in cases if v['focus']}
    assert len(wanted)==len(papers)==44 and sum(v['key'] for v in papers)==8
    assert set(wanted)=={v['line'] for v in papers}
    for v in papers:
        assert all(v[k]==value for k,value in wanted[v['line']].items())
        assert v['url'].startswith('https://github.com/openai/math/blob/'+z['rev']+'/')
    for k,n in FIXTURES.items():
        obj=read(DATA/(k+'.json'))
        assert obj['worlds']==len(obj['records'])==n
    print('Catalogue and stored table sizes verified',flush=True)
def run(cmd,env=None):
    r=subprocess.run([str(x) for x in cmd],cwd=ROOT,capture_output=True,env=env)
    if r.returncode:
        print((r.stdout+r.stderr).decode('utf8','replace')[-8000:],file=sys.stderr)
        raise RuntimeError(f'failed {cmd[0]} ({r.returncode})')
    return r.stdout
def lean(binary):
    print(run([binary,'--version']).decode('utf8','replace').strip(),flush=True)
    for f in sorted((ROOT/'proofs').glob('*.lean')):
        z=run([binary,f]).decode('utf8','replace')
        assert 'sorryAx' not in z and 'declaration uses' not in z,z
        print('Verified',f.name,z.strip(),flush=True)
def run_complete_stage(script, *options):
    subprocess.run([sys.executable, '-I', '-B', '-X', 'utf8', str(ROOT/script), *options],
                   cwd=ROOT, check=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean',help='path to the Lean binary, tested on 4.19.0')
    p.add_argument('--quick',action='store_true',help='check files only, skip recomputing pure Python results')
    p.add_argument('--only',nargs='+',choices=MODULES,help='subset of the offline Python checks')
    p.add_argument('--export',type=Path,help='write a new copy in a NEW directory')
    p.add_argument('--all-phases',action='store_true',
                   help='include baseline, Phase 6 and Phase 7B checks, requiring a clean phase6/ directory')
    a=p.parse_args()
    if a.all_phases and (a.only or a.export):
        p.error('--only and --export select earlier experiments. Omit --all-phases to use them.')
    if a.all_phases and a.quick and a.lean:
        p.error('For all phases, use --quick for inventories or --lean for a full run.')
    if a.export and a.quick:p.error('--quick prevents export')
    if a.export:a.export.mkdir(parents=True,exist_ok=False)
    print(sys.version,flush=True)
    manifest(ROOT)
    meta()
    if a.all_phases and not a.quick:
        run_complete_stage('baseline/verify.py')
    if not a.quick:
        for name in a.only or MODULES:
            start=time.monotonic()
            result=canonical(importlib.import_module(name).audit())
            file=name+'.json'
            if a.export:(a.export/file).write_bytes(result)
            assert result==(DATA/file).read_bytes(),name+' recomputation mismatch'
            print('Verified',name,len(result),'bytes',round(time.monotonic()-start,2),'s',flush=True)
    if a.lean:lean(a.lean)
    if a.all_phases:
        options = ['--strict']
        if a.quick:
            options.append('--quick')
        if a.lean:
            options.extend(['--lean', a.lean])
        run_complete_stage('phase6/check.py', *options)
        phase7b = ['--lean', a.lean] if a.lean else ['--quick']
        run_complete_stage('research/phase7b/check.py', *phase7b)
    print('All selected checks passed.',flush=True)
if __name__=='__main__':main()
