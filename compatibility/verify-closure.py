#!/usr/bin/env python3
"""Build a patched target closure from empty project artifacts."""
import concurrent.futures,csv,os,pathlib,subprocess,sys
repo=pathlib.Path(__file__).resolve().parents[1]
src=pathlib.Path(sys.argv[1]).resolve(); cache=pathlib.Path(sys.argv[2]).resolve(); tool=pathlib.Path(sys.argv[3]).resolve(); target=sys.argv[4]
out=pathlib.Path(sys.argv[5]).resolve(); out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()): raise SystemExit('Output directory must be empty for an independent rebuild')
with (repo/'catalog/mission-modules.tsv').open() as f: rows={r['module']:r for r in csv.DictReader(f,delimiter='\t')}
seen=set();todo=[target]
while todo:
    m=todo.pop()
    if m in seen: continue
    seen.add(m);todo.extend(rows[m]['direct_project_imports'].split())
env=dict(os.environ,LEAN_PATH=':'.join([str(p/'.lake/build/lib/lean') for p in sorted((cache/'.lake/packages').iterdir()) if p.is_dir()]+[str(out),str(tool/'lib/lean')]))
status={}; (out/'MarkovScattering').mkdir(exist_ok=True)
def build(m):
    bad=[d for d in rows[m]['direct_project_imports'].split() if status.get(d) != 0]
    if bad: return m,1,'blocked: '+', '.join(bad)
    p=subprocess.run([str(tool/'bin/lean'),'--trust=0','-o',str(out/(rows[m]['source'].replace('.lean','.olean'))),rows[m]['source']],cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=300)
    return m,p.returncode,p.stdout
for rank in sorted({int(rows[m]['topological_rank']) for m in seen}):
    with concurrent.futures.ThreadPoolExecutor(max_workers=int(os.environ.get("MARKOV_LEAN_WORKERS", "2"))) as pool:
        for m,code,log in pool.map(build,sorted(m for m in seen if int(rows[m]['topological_rank'])==rank)):
            status[m]=code
            if code: print(m,log,flush=True)
    print('rank',rank,'pass',sum(x==0 for x in status.values()),'of',len(status),flush=True)
print('RESULT',target,'passed',sum(x==0 for x in status.values()),'of',len(seen),flush=True)
raise SystemExit(any(status.values()))
