"""Check Std-only proofs and the addenda importing the unchanged Semantic module."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json, os, re, subprocess, sys

D=Path(__file__).resolve().parents[1]
ORIG='0590355363222b1fe306f8c5a566cc8cd18245c5520937dea0753e25d921f483'
ALLOWED={'Classical.choice','Quot.sound','propext'}


def check(lean,files):
    assert __debug__
    env=os.environ.copy()
    result={}
    def run(args):
        q=subprocess.run([lean]+args,cwd=D/'lean',env=env,encoding='utf-8',errors='replace',
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=1500)
        if q.returncode:
            raise RuntimeError(str(args)+'\n'+q.stdout)
        return q.stdout
    assert '4.19.0' in run(['--version'])
    with TemporaryDirectory(prefix='check_',dir=D/'audit') as tmp:
        env['LEAN_PATH']=tmp
        built=set()
        def build(name):
            if name in built:
                return
            assert re.fullmatch('[A-Za-z0-9_]+',name)
            p=D/'lean'/(name+'.lean')
            b=p.read_bytes()
            digest=hashlib.sha256(b).hexdigest()
            if name=='Semantic':
                assert digest==ORIG
            s=b.decode('utf-8-sig')
            assert not re.search(r'\b(sorryAx|sorry|axiom|admit|native_decide)\b',s)
            deps=re.findall(r'^import (.+)$',s,re.M)
            assert deps and set(deps)<={'Std','Semantic','Conflict','LocalCount','Stack','Guard','Thrifty','Disperser','Binary','Family','Honest','Triangle','Wring','Margin','Frequency','Mix','Signature','Shift','Eight','EndToEnd','Seeds','Windows','Volume','Rates','Segments','Explicit','Boolean','Ports','Bridge','Rooted','Dag','Guess','Band','FullDag','Visits','LocalPrice','Packing','Charges','History','Optimum','Assembly'}
            for d in deps:
                if d!='Std':
                    build(d)
            out=run(['-o',str(Path(tmp)/(name+'.olean')),p.name])
            if 'warning:' in out or 'error:' in out:
                raise RuntimeError(out)
            names=re.findall(r"^'([^']+)' (?:depends on axioms|does not depend)",out,re.M)
            assert len(names)==s.count('#print axioms')>0,(name,out)
            for raw in re.findall(r'depends on axioms: \[([^\]]*)\]',out):
                assert set(raw.split(', '))<=ALLOWED
            result[p.name]=dict(sha256=digest,imports=deps,lines=len(s.splitlines()),
                                reports=out.strip().splitlines())
            built.add(name)
        for arg in files:
            build(arg)
    return result


if __name__=='__main__':
    names=sys.argv[2:] or [p.stem for p in sorted((D/'lean').glob('*.lean'))]
    print(json.dumps(check(sys.argv[1],names),sort_keys=True,indent=2))
