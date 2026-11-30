#!/usr/bin/env python3
"""Export diffs for a target's complete original module dependency closure."""
import csv, difflib, hashlib, json, pathlib, sys
repo=pathlib.Path(__file__).resolve().parents[1]
src=repo/'original-lean-4.24'
scratch=pathlib.Path(sys.argv[1]); target=sys.argv[2]; dest=pathlib.Path(sys.argv[3])
with (repo/'catalog/mission-modules.tsv').open() as f:
    rows={r['module']:r for r in csv.DictReader(f,delimiter='\t')}
seen=set(); todo=[target]
while todo:
    m=todo.pop()
    if m in seen: continue
    seen.add(m);todo.extend(rows[m]['direct_project_imports'].split())
out=[]; hashes={}; patched_hashes={}; changed=[]
for m in sorted(seen):
    r=rows[m]; path=r['source']; p=src/path; q=scratch/path
    assert hashlib.sha256(p.read_bytes()).hexdigest()==r['source_sha256'], path
    hashes[path]=r['source_sha256']
    patched_hashes[path]=hashlib.sha256(q.read_bytes()).hexdigest()
    a=p.read_text().splitlines(keepends=True);b=q.read_text().splitlines(keepends=True)
    if a!=b:
        changed.append(path); out.extend(difflib.unified_diff(a,b,fromfile='a/'+path,tofile='b/'+path))
dest.write_text(''.join(out)); dest.with_suffix('.manifest.json').write_text(json.dumps({'target':target,'lean':'4.33.1','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','modules':len(seen),'changed':changed,'original_sha256':hashes,'patched_sha256':patched_hashes},indent=2)+'\n')
print('modules',len(seen),'changed',len(changed))
