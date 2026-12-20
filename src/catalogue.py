"""Independent public corpus audit. This module never reads research inputs.
Default: no network, local index only. --fetch: read-only public GitHub HTTP.
"""
import argparse,concurrent.futures,hashlib,html,json,re,subprocess,sys,time
from pathlib import Path
from urllib.parse import quote
REV='25d68c071b4859f800ddbe07a3d51f37830104d2'
RAW='https://raw.githubusercontent.com/openai/math/'+REV+'/'
API='https://api.github.com/repos/openai/math/git/trees/'
SUB='3eaddf079c7afb4d5823d773b055f341427e646d'
CONTENTS='c9e389cdccda7b8a6dac719f2edbff4dfd4e989e'
FAM={106,119,122,126,127,129,132,133,134,139,140,157,158,184,284,379}
EXTRA={5872,5881,5890,5926,7084}
EIGHT={3118,3127,3243,3252,3261,3366,3375,9186}
def oid(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()
def urlread(file,url,fetch,sha=None):
    if not file.is_file() and fetch:
        assert url.startswith((API,RAW))
        print('GET',file.name,flush=True)
        r=subprocess.run(['curl.exe' if sys.platform=='win32' else 'curl','--proto','=https','-fsS','--retry','3','--max-time','125',url],capture_output=True)
        if r.returncode:raise IOError((r.returncode,r.stderr[:220]))
        if sha is not None:assert oid(r.stdout)==sha, file.name
        with file.open('xb') as f:f.write(r.stdout)
    data=file.read_bytes()
    if sha is not None:assert oid(data)==sha,file.name
    return data
def index(r,fetch):
    root=json.loads(urlread(r/'root.json',API+REV,fetch))
    assert root['sha']==REV and not root['truncated']
    pins={item['path']:item['sha'] for item in root['tree']}
    assert pins['preprints']==SUB and pins['CONTENTS.md']==CONTENTS
    tree=json.loads(urlread(r/'preprints.json',API+SUB+'?recursive=1',fetch))
    assert tree['sha']==SUB and not tree['truncated']
    sources={t['path']:t for t in tree['tree']}
    lines=urlread(r/'CONTENTS.md',RAW+'CONTENTS.md',fetch,CONTENTS).decode('utf8').splitlines()
    papers=[]
    for i,line in enumerate(lines,1):
        h=re.search(r'\*\*(\d+)\. (.+?)\*\*',line)
        if h:family=int(h.group(1))
        a=re.search(r'\[(.+?)\]\(preprints/(.+?\.pdf)\)',line)
        if a:
            path=a.group(2)
            assert path in sources and '..' not in path and not path.startswith('/')
            papers.append(dict(family=family,line=i,title=html.unescape(a.group(1)),path=path,
                               blob=sources[path]['sha'],bytes=sources[path]['size'],
                               focus=(family in FAM or i in EXTRA),key=i in EIGHT))
    assert (len(papers),len(set(c['family'] for c in papers)),sum(t['key'] for t in papers))==(756,381,8)
    return papers
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('cache',type=Path)
    a.add_argument('--fetch',action='store_true')
    a.add_argument('--scope',choices=['none','key','focus','all'],default='none')
    a.add_argument('--index',type=Path,help='optional NEW file')
    opt=a.parse_args()
    r=opt.cache
    if opt.fetch:r.mkdir(parents=True,exist_ok=True)
    ps=index(r,opt.fetch)
    if opt.index:
        with opt.index.open('x',encoding='utf-8',newline='\n') as f:
            json.dump(dict(rev=REV,subtree=SUB,index=CONTENTS,papers=ps),f,indent=1,ensure_ascii=False)
            f.write('\n')
    chosen=[c for c in ps if c.get(opt.scope,opt.scope=='all')]
    print('Catalogue',len(ps),'focus',sum(t['focus'] for t in ps),'selected',len(chosen),'bytes',sum(c['bytes'] for c in chosen),flush=True)
    def task(c):
        target=r/(str(c['line'])+'.pdf')
        if not target.is_file(): time.sleep(0.5)
        payload=urlread(target,RAW+'preprints/'+quote(c['path']),opt.fetch,c['blob'])
        assert payload.startswith(b'%PDF-') and len(payload)==c['bytes']
        return c['line']
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        fs={pool.submit(task,c):c['line'] for c in chosen}
        errors=[]
        for future in concurrent.futures.as_completed(fs):
            if future.exception():errors.append((fs[future],str(future.exception())[:240]))
    print('Git blobs checked',len(chosen)-len(errors),'failed',len(errors),errors[:6])
    if errors:raise SystemExit(1)
if __name__=='__main__':main()
