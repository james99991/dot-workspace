"""Generate only the two literal endpoints of the nominal deep cut."""
from pathlib import Path
import subprocess,sys
script=Path(__file__).with_name('emit-tall-batch.py')
probe=Path(sys.argv[1])
print("""import H452TallCut
namespace BB6.H452
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 4096""")
for a,b,field in ((0,32,'Source'),(800,812,'Target')):
    stem=f'def tallBatch{a}to{b}{field} : TallCutEntry :='
    source=subprocess.check_output([sys.executable,str(script),str(probe),str(a),str(b)],text=True)
    records=[line for line in source.splitlines() if line.startswith(stem)]
    assert len(records)==1, stem
    print(records[0])
print('end BB6.H452')
