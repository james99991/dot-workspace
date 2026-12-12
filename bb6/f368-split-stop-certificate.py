"""Split a deterministic finite-product certificate into kernel-sized modules."""
from pathlib import Path
import re
import sys
src, target = Path(sys.argv[1]), Path(sys.argv[2])
text = src.read_text()
parts = re.split(r"^private def (cut|agree|guard)Data0 ", text, flags=re.M)
base = src.stem
ns = "BB6.F368." + base.removeprefix("F368")
pre = parts[0]
tail_at = parts[-1].index("def guardRoots")
tail = parts[-1][tail_at:]
parts[-1] = parts[-1][:tail_at]
assert len(parts) == 7
target.mkdir(parents=True, exist_ok=True)
def write(stem, body):
    (target / f"{stem}.lean").write_text(body.strip() + "\n")

write(base + "Core", pre.replace("private theorem mergeChecks","theorem mergeChecks")
      .replace("private theorem stopModelEq","theorem stopModelEq") + "\nend " + ns)
def module(imports, body):
    return "\n".join(f"import {m}" for m in imports) + f"""

namespace {ns}
open BB6.F368.FiniteProduct (Row Model Follows)
open BB6.F368.CompactProduct
open BB6.F368.FatalProductCertificate (allowed model)
open BB6.F368.StopLeftShape (leftShort)
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000

{body}
end {ns}
"""
groups = []
for k in range(1,len(parts),2):
    tag, t = parts[k:k+2]
    t = "private def "+tag+"Data0 "+t
    data, claims = t.split(f"private theorem {tag}Slice0 ",1)
    claims = f"private theorem {tag}Slice0 "+claims
    at = claims.index(f"private theorem {tag}Join")
    slices = re.split(f"(?=^private theorem {tag}Slice)",claims[:at],flags=re.M)[1:]
    joins = claims[at:].replace(f"private theorem {tag}Checked",f"theorem {tag}Checked")
    stem = base + tag.capitalize()
    write(stem+"Data", module([base+"Core"],data))
    imports = []
    for i in range(0,len(slices),80):
        part = f"{stem}Slice{i//80}"
        body = "".join(slices[i:i+80]).replace("private theorem","theorem")
        write(part,module([stem+"Data"],body))
        imports.append(part)
    write(stem+"All",module(imports,joins))
    groups.append(stem+"All")
tail = tail[:tail.rindex("end "+ns)]
write(base,module(groups,tail))
