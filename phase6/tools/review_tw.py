"""Independent finite review scripts and a fresh two-module Lean check for TW."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib,json,os,re,shutil,subprocess,sys,venv
D=Path(__file__).resolve().parents[1]

def check(lean):
    assert __debug__
    env={k:v for k,v in os.environ.items() if not k.startswith(('PYTHON','LEAN_PATH','LEAN_SRC_PATH','LAKE_','VIRTUAL_ENV'))}
    with TemporaryDirectory(prefix='wt_',dir=D) as tmp:
        root=Path(tmp)
        env['LEAN_PATH']=str(root)
        def run(cmd):
            p=subprocess.run(cmd,cwd=root,env=env,capture_output=True,text=True,encoding='utf8',timeout=300)
            if p.returncode or p.stderr.strip() or re.search('sorryAx|warning:|error:',p.stdout):
                raise RuntimeError((p.stdout+p.stderr)[:4200])
            return p.stdout
        res={'lean':run([lean,'--version']).strip(),'files':{}}
        assert '4.19.0' in res['lean']
        for f in (D/'source/lean/Semantic.lean',D/'formal/TWWindow.lean'):
            b=f.read_bytes()
            assert not re.search(rb'\b(axiom|sorry|sorryAx|admit|native_decide)\b',b)
            (root/f.name).write_bytes(b)
            o=run([lean,'-o',f.stem+'.olean',f.name])
            assert o.count('depends on axioms')+o.count('does not depend')==b.count(b'#print axioms')
            for a in re.findall(r'depends on axioms: \[([^\]]+)\]',o):
                assert set(a.split(', '))<={'Classical.choice','Quot.sound','propext'}
            res['files'][f.name]=dict(sha256=hashlib.sha256(b).hexdigest(),output=o.splitlines())
        cfg=root/'v'
        venv.EnvBuilder(with_pip=False,system_site_packages=False,symlinks=False).create(cfg)
        py=cfg/('Scripts/python.exe' if os.name=='nt' else 'bin/python')
        shutil.copyfile(D/'tools/check_tw.py',root/'check_tw.py')
        got=json.loads(run([str(py),'-I','-B','-X','utf8','check_tw.py']))
        assert got==json.loads((D/'evidence/tw.json').read_bytes())
        res['finite']=got
        return res
if __name__=='__main__':
    print(json.dumps(check(sys.argv[1] if len(sys.argv)>1 else 'lean'),indent=2,sort_keys=True))
