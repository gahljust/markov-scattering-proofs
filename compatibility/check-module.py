#!/usr/bin/env python3
import os, pathlib, subprocess, sys
scratch=pathlib.Path(os.environ['MARKOV_PORT_SCRATCH'])
cache=pathlib.Path(os.environ['MARKOV_PORT_CACHE'])/'.lake/packages'
toolchain=pathlib.Path(os.environ['MARKOV_PORT_TOOLCHAIN'])
path=':'.join(str(p/'.lake/build/lib/lean') for p in sorted(cache.iterdir()) if p.is_dir())+':'+str(scratch/'build')+':'+str(toolchain/'lib/lean')
name=sys.argv[1]; source='MarkovScattering/'+name+'.lean'; out=scratch/'build/MarkovScattering'/(name+'.olean')
raise SystemExit(subprocess.call([str(toolchain/'bin/lean'),'--trust=0','-o',str(out),source],cwd=scratch,env=dict(os.environ,LEAN_PATH=path)))
