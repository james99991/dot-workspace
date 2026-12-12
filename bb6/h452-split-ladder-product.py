"""Split generated product proofs by primitive transition."""
from pathlib import Path
import re,sys
source,target=Path(sys.argv[1]),Path(sys.argv[2])
text=source.read_text()
a=text.index("private def dataRows0_0")
b=text.index("def tailRight",a)
ns="BB6.H452.LadderCertificate"
target.mkdir(parents=True,exist_ok=True)
(target/"H452LadderCertificateCore.lean").write_text(text[:a]+text[b:])
blocks=re.split(r"(?=^private def dataRows\d+_0 )",text[a:b],flags=re.M)
header="""import H452LadderCertificateCore
namespace BB6.H452.LadderCertificate
open BB6.H452.Backward
open BB6.H452.GatePreimage
open BB6.H452.LadderSupport
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
"""
imports=[]
for block in blocks:
    if not block:continue
    index=re.match(r"private def dataRows(\d+)_0",block).group(1)
    name="H452LadderCertificateRule"+index
    (target/(name+".lean")).write_text(header+block+"end "+ns+"\n")
    imports.append(name)
(target/"H452LadderCertificate.lean").write_text("".join("import "+s+"\n" for s in imports))
