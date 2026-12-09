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
weak_modules = ["SixthOrdinaryWeak", "SeventhRechargeWeak", "OrdinaryWeak", "OrdinaryWeakRun", "H452OrdinaryRetainedSpend"]
for m in late_modules + weak_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

# Split the existing generated literal mixed-band certificate across small
# modules to bound Lean's peak memory. Keep the same macro-clock semantics.
mixed = (here / "MixedSupport.inc").read_text() + subprocess.check_output(
    ["node", str(bb / "h452-postband-mixed.cjs")], text=True) + (here / "MixedFinish.inc").read_text()
mixed = re.sub(r"^private (def|theorem)", r"\1", mixed, flags=re.M)
cuts = [m.start() for m in re.finditer(r"^theorem bH452PostBandMixedPart(?:0|20|40|60|80) ", mixed, re.M)]
assert len(cuts) == 5
options = ("set_option maxHeartbeats 6000000\nset_option maxRecDepth 8192\n"
           "set_option exponentiation.threshold 4096\n")
mixed_modules = ["UnifiedMixedPrefix"]
for i, (start, stop) in enumerate(zip([0]+cuts, cuts+[len(mixed)])):
    name = f"UnifiedMixedSuffix{i}"
    body = re.sub(r"^(?:section|end)\s*$", "", mixed[start:stop], flags=re.M)
    module(name, [mixed_modules[-1]], options + body)
    mixed_modules.append(name)
mixed_modules.append("MixedD2Compose")
for m in ("UnifiedMixedPrefix", "MixedD2Compose"):
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

return_modules = ["MixedZeroPrefix", "MixedUniformBudget", "MixedUniformMark",
                  "MixedLeftUniform", "MixedFixedUniform", "MixedUniformZero", "MixedUnifiedReturn",
                  "MixedCutToPreDonorUniform", "MixedRawMargin"]
for m in return_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

calibrated_modules = ['MixedUniformNeeds', 'MixedUniformInitial', 'MixedTerminalUniform', 'MixedUniformReach', 'MixedCalibratedUniform', 'MixedCalibratedToPreDonor']
for m in calibrated_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

entry_modules = ['MixedOldTailUniform', 'MixedFirstPeelSplitUniform', 'MixedShortPrefixUniform', 'MixedRawNewPrefixUniform', 'MixedHighUniformBook', 'MixedFixedPeelUniform', 'MixedSharpNewPeel', 'MixedCutNewPeelUniform', 'MixedResetPeelUniform', 'MixedD2ToPreDonorUniform']
for m in entry_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

strip_modules = ['MixedBorrowedStrip', 'MixedShortLargeMargin', 'MixedSharpRailMargin', 'MixedCutRailMargin', 'MixedSharpBorrowed', 'MixedCutStripMargin', 'MixedOldStripBudget', 'MixedResetPeelStrip', 'MixedPeelUniformMerge', 'MixedExactFifthRail', 'MixedResetPeelRailMargin', 'MixedExactSuffix', 'MixedCutLastSource', 'MixedCutPinnedRails', 'MixedInheritedCutAt', 'MixedZeroWritten', 'MixedOldMarkTransport', 'MixedReachStripMargin', 'MixedCutOldStripSource', 'MixedCutLastThreeStrip', 'MixedStripNeeds', 'MixedStripInitial', 'MixedStripTerminalNeeds', 'MixedCalibratedStrip', 'MixedMarkedExactSuffix', 'PreDonorStrip', 'PreDonorFixedControls', 'MixedCutToPreDonorZ', 'MixedFixedStripMargins', 'MixedLeftStripTall', 'MixedPrefixSpend', 'MixedZeroStripBudget', 'MixedZeroStripMargins', 'PreDonorStrip366', 'MixedStripPlan', 'MixedStripJoin', 'MixedStripTailCases', 'MixedCutThroughStrip', 'MixedCalibratedThroughStrip', 'MixedD2ThroughStrip', 'MixedUniformReachLast', 'MixedCalibratedLast', 'MixedCalibratedToPreDonorZ', 'MixedD2ToPreDonorZ', 'StripOutputReserve', 'StripThroughThinBase', 'StripThroughThin', 'MixedStripExactRail', 'MixedStripMark', 'MixedD2StripMarkLink']
thin_modules = ['MixedStripThinControls', 'MixedD2ThroughThinLink', 'MixedZeroDoubleMargins', 'MixedFixedDoubleMargins', 'MixedZeroDoubleShape', 'MixedStripDoublePlan', 'MixedStripTailDoubleCases', 'MixedLeftStripDouble', 'MixedStripDoubleControls', 'MixedCutThroughThin', 'MixedBorrowedDouble', 'MixedOldDoubleBudget', 'MixedOlderBillDoubleReserve', 'MixedCutRailDoubleMargin', 'MixedResetPeelRailDoubleMargin', 'MixedCutOldDoubleSource', 'MixedCutLastThreeDouble', 'MixedDoubleNeeds', 'MixedDoubleInitial', 'MixedDoubleTerminalNeeds', 'MixedReachDoubleMargin', 'MixedCalibratedDoubleStrip', 'MixedCalibratedThroughThin', 'MixedD2ThroughThin']
thin_broad_modules = ['ThinStartupHealthArithmetic', 'ThinOldRailAffine', 'ThinCalibratedAffine', 'ThinBroadHealth', 'ThinAfterStripBroad', 'ThinCutThroughBroad', 'ThinCalibratedBroad', 'ThinResetBroad', 'ThinCalibratedThroughBroad', 'ThinD2Broad']
thin_protected_modules = ['ThinOldRailAffineFirst', 'ThinStartupFixedHealth', 'ThinStartupEndPayments', 'ThinStartupTailAffine', 'ThinStartupTailHealth', 'ThinStartupHealthDef', 'ThinStartupIndexHealth', 'ThinAfterStripProtected', 'ThinCutThroughProtected', 'ThinResetProtected', 'ThinCalibratedProtected', 'ThinCalibratedThroughProtected', 'ThinD2Protected']
for m in strip_modules + thin_modules + thin_broad_modules + thin_protected_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

# The 427 counted startup calls include 403 explicit table steps.
# Reuse the repository generator and keep the kernel's working set
# bounded by splitting at whole theorem declarations.
for m in ["ThinNextTall", "ThinNextMarked", "ThinLeadArithmetic", "ThinReadyToF4", "ThinAfterStripToF4"]:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))
startup = subprocess.check_output(["node", str(bb / "h452-normalization-startup.cjs")], text=True)
suffix = (renewal / "buried-floor-normalize-startup.inc").read_text()
suffix = suffix[:suffix.rfind("\nsection\n", 0, suffix.index("def h452NormalizeStripWrites"))]
suffix = suffix.replace("postPeelSweepOlderLength", "h452SweepOlderPrefixLength")
startup = re.sub(r"^(?:section|end)\s*\n", "", startup + suffix + "\n", flags=re.M)
cuts = [m.start() for m in re.finditer(r"^theorem bH452NormalizeStartupPart(?:0|20|40|60|80|100|120) |^theorem bH452NormalizeStartup ", startup, re.M)]
assert len(cuts) == 8
startup_modules = ["ThinNextTall", "ThinNextMarked"]
startup_options = (
    "set_option maxHeartbeats 6500000\nset_option maxRecDepth 65536\n"
    "set_option exponentiation.threshold 4096\nset_option linter.unusedSimpArgs false\n"
)
for i, (start, stop) in enumerate(zip([0]+cuts, cuts+[len(startup)])):
    name = f"ThinNextStartup{i}"
    module(name, [startup_modules[-1]], startup_options + startup[start:stop])
    startup_modules.append(name)
startup_modules += ["ThinLeadArithmetic", "ThinReadyToF4", "ThinAfterStripToF4"]

local_f4_modules = ['ThinWideLedger', 'ThinWideLedgerSplit', 'ThinWideLedgerSuffix', 'ThinFixedWideMargins', 'ThinWideOldControls', 'ThinWideLeftControls', 'ThinWideControlJoin', 'ThinCutThroughF4', 'ThinLeadingBorrowed', 'ThinCalibratedWideLead', 'ThinCalibratedF4Input', 'ThinCalibratedThroughF4']
for m in local_f4_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

quarter_f4_modules = ['H452QuarterMargin', 'H452QuarterPullback', 'H452QuarterShortVector', 'H452QuarterHighVector', 'H452QuarterFixedRail', 'H452QuarterBorrowedFirst', 'H452QuarterPeelWindow', 'H452QuarterFullNewVector', 'H452QuarterSharpVector', 'H452QuarterCutVector', 'H452QuarterRawMargin', 'H452NextLatePeelSource', 'H452NextLateRepeatDeposit', 'H452NextLateStripLeftLedger', 'H452NextLateRawTail', 'H452NextLateZeroSource', 'H452NextLateFixedReadback', 'H452NextLateFixedSource', 'H452NextLateExposedSource', 'H452NextLateNearRawFunding', 'H452QuarterResetFirst', 'H452QuarterResetFull', 'H452D2QuarterToF4', 'H452QuarterPhysical']
for m in quarter_f4_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

f4_bank_modules = ['H452NextGapStencil', 'H452NextElevenTail', 'H452NextTallRetired', 'H452F4RightDebit', 'H452F4TallTail', 'H452F4StartupTail', 'H452F4TallHeadTail', 'H452F4StartupHeadTail', 'H452F4ExactDeposits', 'H452F4Controls', 'H452F4RefinedReady', 'H452F4ExactLeftRail', 'H452F4LeftBudget', 'H452F4EndExact', 'H452F4EndBudget', 'H452F4FirstBank', 'H452F4SecondBank', 'H452F4AfterStrip', 'H452F4PredonorCoordinates', 'H452F4CutThroughBank', 'H452F4CalibratedInput', 'H452F4CalibratedBank', 'H452F4ResetFull', 'H452NextGapRawFirstRead', 'H452F4LaterD2ThroughBank', 'H452F4PhysicalBank']
for m in f4_bank_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

upper_eleven_modules = ['H452NextUpperConnectors', 'H452NextUpperJoin', 'H452NextUpperArithmetic', 'H452NextUpperExact', 'H452NextUpperPhysical', 'H452NextUpperSweep', 'H452NextUpperBudgetSeed']
for m in upper_eleven_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

gap_modules = ['H452NextElevenVector', 'H452NextGapLiteral', 'H452NextGapJoin', 'H452NextGapEntry', 'H452NextUpperGapEdges', 'H452NextGapBudget', 'H452NextTallPaid', 'H452NextGapSources', 'H452NextGapInterior', 'H452NextGapRawAffine', 'H452NextGapBoundaryReads', 'H452NextGapCutReads', 'H452NextGapLaunch', 'H452NextGapCombined', 'H452NextGapCombinedInterior', 'H452NextGapCombinedEdges', 'H452NextGapSweepReserve', 'H452NextNormalizationArithmetic', 'H452NextGapFirstCombined', 'H452NextGapStartupCombinedReads', 'H452NextGapActualSlots', 'H452NextGapActualStrip', 'H452NextGapCalibratedStrip', 'H452NextGapD2Strip', 'H452NextGapPhysicalStrip', 'H452NextGapWirePay', 'H452NextGapWireRaw', 'H452NextGapFullWire', 'H452NextGapWireCompleteBudget', 'H452NextGapWireMachine', 'H452NextLatePacking', 'H452NextGapGuarded', 'H452NextLateLeadReads', 'H452NextLateExposed', 'H452NextLateHeadArithmetic', 'H452NextLateFrame', 'H452NextLateFirstVector', 'H452NextLateRestartFrame', 'H452NextLateW2', 'H452NextLateThirdFrame', 'H452NextLateRestartDeposits', 'H452NextLateSecondJoin', 'H452NextLateThirdFunding', 'H452NextLateTwoRestarts', 'H452NextLateFirstFunding', 'H452NextLateAllRounds', 'H452NextGapStripPayload', 'H452NextGapTied', 'H452NextLateStripFunding', 'H452NextLateDonorBalances', 'H452NextLateTailDrift', 'H452NextLateOrdinaryCredits', 'H452NextLateFromTiedStrip', 'H452MarkedSuffixSpend']
for m in gap_modules:
    shutil.copyfile(here / (m + ".lean"), work / (m + ".lean"))

if args.generate_only:
    raise SystemExit(0)

env = {**os.environ, "LEAN_PATH": str(work)}
allowed = {"propext", "Classical.choice", "Quot.sound"}
names = []
for m in ["CanonicalRenewal", "CanonicalD2LowReserve5", "ShallowD2Core"] + late_modules + weak_modules + mixed_modules + return_modules + calibrated_modules + entry_modules + strip_modules + thin_modules + thin_broad_modules + thin_protected_modules + startup_modules + local_f4_modules + quarter_f4_modules + f4_bank_modules + upper_eleven_modules + gap_modules:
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
assert "BB6.H452.bH452LaterD2ThroughMixedBandOfHalfCounts" in names
assert "BB6.H452.bH452PostPeelCutToPreDonorExactWithUniformMargin" in names
assert "BB6.H452.h452MixedCutUniformFromRaw" in names
assert "BB6.H452.bH452CalibratedTerminalThroughPreDonorUniform" in names
assert "BB6.H452.bH452LaterD2ThroughPreDonorOfHalfCounts" in names
assert "BB6.H452.bH452LaterD2ThroughStripOfHalfCounts" in names
assert "BB6.H452.bH452LaterD2ThroughPreDonorZOfHalfCounts" in names

assert 'BB6.H452.h452LaterStripGoalWithMarkedWord' in names
assert 'BB6.H452.h452StartupMarkedRailOfStrip' in names
assert 'BB6.H452.bH452PreDonorThrough366AndThin' in names
assert 'BB6.H452.bH452LaterD2ThroughThinOfHalfCounts' in names
assert 'BB6.H452.bH452LaterD2ThroughThinBroadOfHalfCounts' in names
assert 'BB6.H452.bH452LaterD2ThroughThinProtectedOfHalfCounts' in names
assert 'BB6.H452.bH452AfterStripThroughF4WithLeadingBounds' in names
assert 'BB6.H452.bH452CalibratedTerminalThroughF4OfLocalMargin' in names
assert 'BB6.H452.bH452LaterD2ThroughF4FromQuarters' in names
assert 'BB6.H452.bH452LaterD2ThroughF4FromPhysicalQuarters' in names
assert 'BB6.H452.bH452LaterD2ThroughSecondBankFromPhysicalQuarters' in names
assert 'BB6.H452.bH452LaterD2ToElevenFromPhysicalQuarters' in names
assert 'BB6.H452.bH452AfterElevenFromUpper' in names
assert 'BB6.H452.bH452GapEntryAfterUpper' in names
assert 'BB6.H452.bH452RunFromGapEntry' in names

assert 'BB6.H452.h452GapCutRead' in names
assert 'BB6.H452.h452GapStartupR29' in names
assert 'BB6.H452.h452GapRetiredInteriorCombined' in names
assert 'BB6.H452.h452CombinedLateDonor' in names
assert 'BB6.H452.h452CombinedFinalPayers' in names
assert 'BB6.H452.h452GapSweepCombinedPayer' in names
assert 'BB6.H452.h452GapSweepTerminal' in names
assert 'BB6.H452.h452LateRestartFront' in names

assert 'BB6.H452.h452GapFirstCombinedRaw' in names
assert 'BB6.H452.h452GapStartupTwoReads' in names
assert 'BB6.H452.h452GapProtectedSlotsRead' in names
assert 'BB6.H452.bH452PostPeelCutThroughStripWithIndexedAncestry' in names
assert 'BB6.H452.bH452CalibratedTerminalThroughRawIndexedStrip' in names
assert 'BB6.H452.bH452LaterD2ThroughRawIndexedStrip' in names
assert 'BB6.H452.bH452LaterD2ThroughIndexedStripFromPhysicalQuarters' in names

assert 'BB6.H452.h452GapPredonorRead' in names
assert 'BB6.H452.h452StartupWirePaidFromProtected' in names
assert 'BB6.H452.h452GapRawWirePayment' in names
assert 'BB6.H452.bH452LaterD2ToFundedWireEleven' in names
assert 'BB6.H452.bH452LaterD2ToFundedGap' in names
assert 'BB6.H452.h452ClockBudgetFromPaidWire' in names
assert 'BB6.H452.bH452GuardedD2ThroughLongGap' in names
assert 'BB6.H452.h452LateStartupLeadRead' in names
assert 'BB6.H452.h452LateDeepPreimage18' in names
assert 'BB6.H452.h452LatePeelIndexedSource' in names
assert 'BB6.H452.h452LateInheritedClockBudget' in names
assert 'BB6.H452.h452LateStartupExposesAll' in names
assert 'BB6.H452.h452LateAllExposed' in names
assert 'BB6.H452.h452LateZeroBridge' in names
assert 'BB6.H452.h452LateZeroBridgeFunds' in names
assert 'BB6.H452.h452LateRepeatDeposit' in names
assert 'BB6.H452.h452LateRepeatDepositFunds' in names
assert 'BB6.H452.bH452LateFirstReversalExact' in names
assert 'BB6.H452.bH452LateReversalThroughRestartFrame' in names
assert 'BB6.H452.bH452LateEndOfSweepThroughTurnAny' in names
assert 'BB6.H452.bH452LateThirdFrameToDonor' in names
assert 'BB6.H452.h452LateTwoRestartRetained' in names
assert 'BB6.H452.h452LateRestartFunds' in names
assert 'BB6.H452.bH452LatePaidSecondRound' in names
assert 'BB6.H452.h452LateThirdInheritedFunds' in names
assert 'BB6.H452.bH452LateFirstReversalThroughDonor' in names
assert 'BB6.H452.bH452LateFundedFrameThroughAllRounds' in names
assert 'BB6.H452.h452LateStripProducesPayload' in names
assert 'BB6.H452.bH452GuardedD2ThroughLongGapTied' in names
assert 'BB6.H452.bH452LateFromFundedTiedStrip' in names
assert 'BB6.H452.h452LateDonorHeadPhysical' in names
assert 'BB6.H452.h452LateDonorColumnPhysical' in names
assert 'BB6.H452.h452LateExactMinimumSpendsExposed' in names

assert 'BB6.H452.h452QuarterHighDepositPrefix' in names
assert 'BB6.H452.h452QuarterPeelAllNewExact' in names
assert 'BB6.H452.h452QuarterNewRawRead' in names
assert 'BB6.H452.h452StripRawTailCompose' in names
assert 'BB6.H452.h452StripRawTailSharp' in names
assert 'BB6.H452.h452StripTailFundingFromSource' in names
assert 'BB6.H452.h452StripRawTailPhysicalSharp' in names
assert 'BB6.H452.h452PeelRegistersFromInput' in names
assert 'BB6.H452.h452PeelRegistersReadAt' in names
assert 'BB6.H452.h452LateFixedControlReadback' in names
assert 'BB6.H452.h452WideLeftControlsWithRegisterTrace' in names
assert 'BB6.H452.h452StripExposedSourceSharp' in names
assert 'BB6.H452.h452ExposedNewFirstCutFromRaw' in names
assert 'BB6.H452.h452WholeRawFundingOfQuarters' in names
assert 'BB6.H452.bH452LateFromRawFundedTiedStrip' in names
assert 'BB6.H452.bH452MarkedD2CompleteReturn' in names
assert 'BB6.H452.h452MarkedDonorRetainedReadout' in names
assert 'BB6.H452.h452MarkedDonorShallowAnchors' in names
assert 'BB6.H452.h452OrdinaryRightAlignedDepth' in names
assert 'BB6.H452.h452NewExposedNextOrdinary' in names
assert 'BB6.H452.h452OldExposedNextOrdinary' in names
assert 'BB6.H452.h452ExposedPhysicalDonorReadout' in names
assert 'BB6.H452.h452OrdinarySuffixSpent' in names
assert 'BB6.H452.bH452MarkedD2CompleteSuffixTransport' in names
