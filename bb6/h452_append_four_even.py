#!/usr/bin/env python3
"""Assemble the four-block proof as source, without granting the generator any proof trust."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent

def four_even_source():
    generated = subprocess.check_output(
        ["node", str(HERE / "h452-four-even-generator.cjs"), "lean"], text=True
    )
    ancestry = subprocess.check_output(
        ["node", str(HERE / "h452-four-ancestor-generator.cjs")], text=True
    )
    return "\n".join([
        (HERE / "H452FourEvenJoin.lean.inc").read_text(), generated,
        (HERE / "H452FourEvenFinish.lean.inc").read_text(), ancestry,
        (HERE / "H452FourEvenAncestorFinish.lean.inc").read_text(),
    ])

if __name__ == "__main__":
    print("namespace BB6.H452")
    print(four_even_source())
    print("end BB6.H452")
