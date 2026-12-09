import os,re,resource,subprocess,sys,time
from pathlib import Path
source, executable, stem, declaration = sys.argv[1:5]
module = Path(source).resolve().parent
script = Path(source).name
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[module/'proof', module/'split'])))
cmd=[executable,'-j1','-s','131072','-o',stem+'.olean',script]
start=time.monotonic()
with (module/(stem+'.log')).open('wb') as log:
    status=subprocess.run(cmd,cwd=module,env=env,stdout=log,stderr=subprocess.STDOUT).returncode
print(f'returncode={status} elapsed={time.monotonic()-start:.3f}s child_peak_RSS={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}KiB',flush=True)
audit=(module/(stem+'.log')).read_text()
if status: raise SystemExit(f'Lean proof failed: {audit[-4000:]}')
q=re.escape(f"'{declaration}'")
if re.search(q+r' does not depend on any axioms',audit): print('no axioms'); sys.exit()
m=re.search(q+r' depends on axioms: \[([^\]]+)\]',audit)
assert m and set(re.sub(r'\s','',m[1]).split(',')) <= {'propext','Classical.choice','Quot.sound'},audit[-4000:]
print(m[0])
