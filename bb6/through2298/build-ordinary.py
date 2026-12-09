"""Build only the weak ordinary recurrence used in the blank-prefix link."""
from pathlib import Path
import os, shutil, subprocess, sys
work=Path(sys.argv[1]).resolve()
bb=Path(__file__).resolve().parents[1]
src=bb/"later-virtual-cut"
assert (work/"H452LateBase.olean").is_file()
(work/"CanonicalD2LowReserve5.lean").write_text(
    "import H452LateBase\nnamespace BB6.H452\n"
    "set_option maxHeartbeats 6000000\nset_option maxRecDepth 8192\n"+
    (src/"CanonicalLowPrivateHelpers.inc").read_text()+
    (bb/"H452FourEvenD2LowReserve.lean.inc").read_text()+"\nend BB6.H452\n")
modules=["SixthOrdinaryWeak","SeventhRechargeWeak","OrdinaryWeak","OrdinaryWeakRun"]
for module in modules:
    shutil.copyfile(src/(module+".lean"),work/(module+".lean"))
for module in ["CanonicalD2LowReserve5"]+modules:
    subprocess.run(["lean","-j1","-o",module+".olean",module+".lean"],
                   cwd=work,env={**os.environ,"LEAN_PATH":str(work)},check=True)
