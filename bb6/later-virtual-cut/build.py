"""Generate and kernel-check the guarded D2-to-virtual-second-cut corridor."""
from pathlib import Path
import argparse
import gzip
import os
import re
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("work", type=Path, help="directory with the checked H452LateBase olean and its dependencies")
parser.add_argument("--lean", default="lean", help="Lean 4.36.0-rc2 executable")
parser.add_argument("--generate-only", action="store_true", help="write the module sources without running Lean")
args = parser.parse_args()
work = args.work.resolve()
here = Path(__file__).resolve().parent
bb = here.parent
renewal = bb / "renewal"
assert (work / "H452LateBase.olean").is_file(), "missing checked H452LateBase"
def concat(*files):
    return "".join(p.read_text() for p in files)
def module(name, imports, content):
    path = work / (name + ".lean")
    path.write_text("".join(f"import {m}\n" for m in imports)
                    + "namespace BB6.H452\n"
                    + content + "\nend BB6.H452\n")
    return path

module("CanonicalRenewal", ["H452LateBase"], concat(*(
    bb / f"{n}.lean.inc" for n in [
        "H452FourEvenNormalizeFStart", "H452FourEvenNormalizeFToA",
        "H452FourEvenNormalizeSweeps", "H452FourEvenNormalizeSecondCut"])))
module("CanonicalD2LowReserve5", ["H452LateBase"],
    "set_option maxHeartbeats 6000000\nset_option maxRecDepth 8192\n" +
    concat(here / "CanonicalLowPrivateHelpers.inc", bb / "H452FourEvenD2LowReserve.lean.inc"))
fixture = work / "post-w2.json"
fixture.write_bytes(gzip.decompress((renewal / "fixtures/post-w2-2.json.gz").read_bytes()))
args_node = ["node", str(here / "core-compose.cjs"), str(renewal / "buried-floor.inc"), str(fixture)]
generated = subprocess.check_output(args_node, text=True)
sharp = subprocess.check_output([*args_node, "--sharp"], text=True)
module("ShallowD2Core", ["CanonicalRenewal", "CanonicalD2LowReserve5"],
    "set_option exponentiation.threshold 4096\n" + concat(*(
    renewal / (n + ".inc") for n in [
      "shallow-trigger", "shallow-leaf", "buried-floor", "buried-floor-budget",
      "buried-floor-opening", "buried-floor-sharp-rails", "buried-floor-terminal-tail",
      "buried-floor-restart", "buried-floor-first-peel", "buried-floor-marked-cut"]))
    + generated + concat(here / "ShortPenultimateTop.inc") + sharp
    + concat(renewal / "buried-floor-descent-join.inc", renewal / "buried-floor-descent-restart.inc",
        here / "HighPenultimateAnchor.inc", renewal / "buried-floor-descent-peel.inc",
        here / "DescentReserve32.inc"))
late_modules = ["ShallowD2CapsBase", "ShallowD2Caps", "CalibratedD2Peel", "TerminalSecondCut",
                "LaterD2Coverage"]
weak_modules = ["SixthOrdinaryWeak", "SeventhRechargeWeak", "OrdinaryWeak", "OrdinaryWeakRun"]
for m in late_modules + weak_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

if args.generate_only:
    raise SystemExit(0)

env = {**os.environ, "LEAN_PATH": str(work)}
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = []
for m in ["CanonicalRenewal", "CanonicalD2LowReserve5", "ShallowD2Core"] + late_modules + weak_modules:
    print("Checking", m, flush=True)
    r = subprocess.run([args.lean, "-j1", "-o", m + ".olean", m + ".lean"], cwd=work,
                       env=env, text=True, capture_output=True)
    log = r.stdout + r.stderr
    (work / (m + ".log")).write_text(log)
    print(log, end="", flush=True)
    if r.returncode:
        raise SystemExit(r.returncode)
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", log):
        unknown = set(axioms.replace("\n", "").replace(" ", "").split(",")) - allowed
        if unknown:
            raise SystemExit(f"{name}: unexpected axioms {unknown}")
        names.append(name)
assert "BB6.H452.bH452LaterD2ThroughVirtualSecondCutOfHalfCounts" in names
assert "BB6.H452.dTwoCheckedOrdinaryRunWeak_sound" in names
