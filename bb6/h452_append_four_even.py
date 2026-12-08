#!/usr/bin/env python3
"""Assemble the compressed recovery and ancestry proofs."""
from pathlib import Path

HERE = Path(__file__).resolve().parent


def four_even_source():
    return "\n".join((HERE / name).read_text() for name in [
        "H452FourEvenRecursive.lean.inc",
        "H452FourEvenFinish.lean.inc",
        "H452FourEvenRecursiveAncestry.lean.inc",
        "H452FourEvenAncestorFinish.lean.inc",
        "H452FourEvenRelayBudget.lean.inc",
        "H452FourEvenFLoop.lean.inc",
        "H452FourEvenNormalizeFStart.lean.inc",
        "H452FourEvenALoop.lean.inc",
        "H452FourEvenAOddLoop.lean.inc",
        "H452FourEvenALongLoop.lean.inc",
        "H452FourEvenCTwoSeed.lean.inc",
        "H452FourEvenPeelPlan.lean.inc",
        "H452FourEvenFirstPass.lean.inc",
        "H452FourEvenD4Handoffs.lean.inc",
        "H452FourEvenFirstArc.lean.inc",
        "H452FourEvenRestart.lean.inc",
        "H452FourEvenSecondArc.lean.inc",
        "H452FourEvenThirdFourth.lean.inc",
        "H452FourEvenFifth.lean.inc",
        "H452FourEvenSixthPieces.lean.inc",
        "H452FourEvenSixthThin.lean.inc",
        "H452FourEvenSixthJoin.lean.inc",
        "H452FourEvenSixthGeo.lean.inc",
        "H452FourEvenRechargeConnectors.lean.inc",
        "H452FourEvenSeventhTail.lean.inc",
        "H452FourEvenSeventhSeal.lean.inc",
        "H452FourEvenSeventhOpening.lean.inc",
        "H452FourEvenSeventhCorridor1.lean.inc",
        "H452FourEvenSeventhCorridor2.lean.inc",
        "H452FourEvenSeventhCorridor3.lean.inc",
        "H452FourEvenSeventhCorridor4.lean.inc",
        "H452FourEvenSeventhCorridor5.lean.inc",
        "H452FourEvenSeventhRecovered.lean.inc",
        "H452FourEvenSeventhOrdinaryArc.lean.inc",
        "H452FourEvenW12Rollover.lean.inc",
        "H452FourEvenW12Whole.lean.inc",
        "H452FourEvenD2AgedSeal.lean.inc",
        "H452FourEvenD2Calendar.lean.inc",
        "H452FourEvenD2StrongGuard.lean.inc",
        "H452FourEvenD2CheckedRun.lean.inc",
        "H452FourEvenD2LowReserve.lean.inc",
        "H452FourEvenD2Transport.lean.inc",
        "H452FourEvenD2ReserveSplit.lean.inc",
        "H452FourEvenD2ShapeCounterexample.lean.inc",
        "H452FourEvenD2RootDonor.lean.inc",
        "H452FourEvenD2AgedPath.lean.inc",
        "H452FourEvenD2AgedPrepared.lean.inc",
        "H452FourEvenD2AgedUnwind.lean.inc",
        "H452FourEvenD2AgedShortChain.lean.inc",
        "H452FourEvenNormalizeFToA.lean.inc",
        "H452FourEvenNormalizeSweeps.lean.inc",
        "H452FourEvenNormalizeSecondCut.lean.inc",
    ])


if __name__ == "__main__":
    print("namespace BB6.H452")
    print(four_even_source())
    print("end BB6.H452")
