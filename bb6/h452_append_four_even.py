#!/usr/bin/env python3
"""Assemble the compressed recovery proof and the older four-word ancestry."""
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def four_even_source():
    ancestry = subprocess.check_output(
        ["node", str(HERE / "h452-four-ancestor-generator.cjs")], text=True
    )
    return "\n".join([
        (HERE / "H452FourEvenRecursive.lean.inc").read_text(),
        (HERE / "H452FourEvenFinish.lean.inc").read_text(),
        ancestry,
        (HERE / "H452FourEvenAncestorFinish.lean.inc").read_text(),
    ])


if __name__ == "__main__":
    print("namespace BB6.H452")
    print(four_even_source())
    print("end BB6.H452")
