#!/usr/bin/env python3
"""Check the isolated macro transcription and graft its nonduplicate proofs
onto a disposable copy of the exact pinned Cryptids proof."""
import hashlib
from pathlib import Path
import re
import sys
from h452_append_four_even import four_even_source

UPSTREAM_SHA256 = "05cd145a9f1272202e9125a03121d64147be18940b2b3ae284d7e7f037f87f53"
MACHINE = "M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA"


def block(source, name, kind="def"):
    match = re.search(rf"(?m)^{kind} {name}\b[\s\S]*?(?=\n[ \t]*\n)", source)
    if not match:
        raise ValueError(f"missing block: {kind} {name}")
    return match.group()


def normalized(text):
    return re.sub(r"\s+", "", text.replace("ℕ", "Nat"))


def bind(cryptids, workspace):
    target = cryptids / "BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction" / MACHINE / "PriorGuarded.lean"
    upstream_bytes = target.read_bytes()
    if hashlib.sha256(upstream_bytes).hexdigest() != UPSTREAM_SHA256:
        raise ValueError("not the exact pinned source (or local copy already modified)")
    upstream = upstream_bytes.decode()
    local = (workspace / "bb6/H452.lean").read_text()
    start = local.index("abbrev Config :=")
    guard_start = local.index("def rPush ")
    guard_after = local.index("private theorem leftSaturates")
    end = local.rindex("end BB6.H452")
    copied_macros = re.findall(r"(?m)^def (\w+)", local[:start])
    copied_guards = re.findall(r"(?m)^def (\w+)", local[guard_start:guard_after])
    if len(copied_macros) != 18 or len(copied_guards) != 9:
        raise ValueError("unexpected number of copied declarations")
    names = copied_macros + copied_guards
    for name in names:
        if normalized(block(upstream, name)) != normalized(block(local, name)):
            raise ValueError(f"pinned body differs: {name}")
    for name in ("ListCounterMode", "TokL", "TokR"):
        if normalized(block(upstream, name, "inductive")) != normalized(block(local, name, "inductive")):
            raise ValueError(f"pinned datatype differs: {name}")
    if normalized(block(upstream, "startCfg").split(":=", 1)[1]) != normalized(block(local, "macroRoot").split(":=", 1)[1]):
        raise ValueError("pinned root differs")
    extra = local[start:guard_start] + local[guard_after:end]
    # The original module exposes its public theorem signatures. Promote the
    # copied fixture bodies used by those signatures in this disposable file.
    extra = re.sub(r"(?m)^private def (prepared\w+)", r"def \1", extra)
    extra += four_even_source()
    tail = (workspace / "bb6/H452PinnedBridge.lean.inc").read_text()
    ns = f"BusyBeaver.{MACHINE}.PriorGuarded"
    target.write_text(upstream + f"\nnamespace {ns}\n\n" + extra + f"\nend {ns}\n\n" + tail)
    print(f"Matched {len(names)} pinned definitions, three datatypes, and the exact macro root")
    print(f"Generated {target.relative_to(cryptids)}")


if __name__ == "__main__":
    bind(Path(sys.argv[1]), Path(__file__).resolve().parents[1])
