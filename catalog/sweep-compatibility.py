#!/usr/bin/env python3
"""Compile the source inventory in topological order, isolated from either repo."""
import concurrent.futures, csv, hashlib, os, pathlib, re, shutil, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
ORIGINAL = HERE.parent / 'original-lean-4.24'
SCRATCH = pathlib.Path(sys.argv[1]).resolve()
TOOLCHAIN = pathlib.Path(sys.argv[2]).resolve()
CACHE = pathlib.Path(sys.argv[3]).resolve()
SCRATCH.mkdir(parents=True, exist_ok=True)
shutil.copytree(ORIGINAL/'MarkovScattering', SCRATCH/'MarkovScattering', dirs_exist_ok=True)
(SCRATCH/'build/MarkovScattering').mkdir(parents=True,exist_ok=True)
(SCRATCH/'logs').mkdir(exist_ok=True)
with (HERE/'mission-modules.tsv').open() as f: rows=list(csv.DictReader(f, delimiter='\t'))
for row in rows:
    assert hashlib.sha256((SCRATCH/row['source']).read_bytes()).hexdigest()==row['source_sha256'], row['source']
paths = [str(p/'.lake/build/lib/lean') for p in sorted((CACHE/'.lake/packages').iterdir()) if p.is_dir()]
env=dict(os.environ, LEAN_PATH=':'.join(paths+[str(SCRATCH/'build'),str(TOOLCHAIN/'lib/lean')]))
state={}
def run(row):
    name=row['module']; deps=row['direct_project_imports'].split()
    bad=[d for d in deps if state.get(d) != 'pass']
    if bad: return name, 'blocked-project-dependency', ', '.join(bad)
    src=SCRATCH/row['source']; out=SCRATCH/'build'/pathlib.Path(row['source']).with_suffix('.olean')
    try:
        p=subprocess.run([str(TOOLCHAIN/'bin/lean'),'--trust=0','-o',str(out),str(src)],cwd=SCRATCH,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=180)
        output=p.stdout
        (SCRATCH/'logs'/(name+'.log')).write_text(output)
        if p.returncode == 0: return name,'pass',''
        error=next((line for line in output.splitlines() if re.search(r'error(?:\([^)]*\))?:', line)), output.strip().splitlines()[0] if output.strip() else f'exit {p.returncode}')
        status='missing-external-dependency' if ('object file' in error and 'does not exist' in error) or 'unknown module prefix' in error else 'source-error'
        match=re.search(r'of module (Mathlib(?:\.[\w]+)+) does not exist', error)
        if match and not (CACHE/'.lake/packages/mathlib'/pathlib.Path(*match.group(1).split('.')).with_suffix('.lean')).exists():
            status='missing-target-module'
        return name,status,error.replace(str(SCRATCH),'SCRATCH').replace(str(CACHE),'CACHE')
    except subprocess.TimeoutExpired: return name,'timeout','Exceeded 180 seconds'

result=[]
for rank in sorted({int(r['topological_rank']) for r in rows}):
    group=[r for r in rows if int(r['topological_rank'])==rank]
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        for name,status,error in pool.map(run,group):
            state[name]=status; result.append((name,status,error))
    print('rank',rank,'complete',len(result),flush=True)
    with (HERE/'compatibility-4331.tsv').open('w') as f:
        writer=csv.writer(f,delimiter='\t',lineterminator='\n'); writer.writerow(['module','status','first_actionable_error']); writer.writerows(result)
