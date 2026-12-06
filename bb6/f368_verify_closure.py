#!/usr/bin/env python3
"""Compile a pinned standalone F368 Lean import closure; no upstream scripts."""
import argparse
import base64
import concurrent.futures
import hashlib
import json
import lzma
import os
import pathlib
import re
import subprocess
from collections import defaultdict

PIN = "c32e9c1ee5f19900d06c25ca5d7959ec0011924f"
BASE = "im-results/agent45-raw0-far/"
ROOTS = [BASE + "F368Packed302.lean", BASE + "F368Packed302Root.lean"]
TARGETS = {
    "F368.Grammar.RunPacked.packed302_safe",
    "F368.Grammar.RunPacked.packed302_first_pending",
    "F368.Grammar.RunPacked.packed302_nonhalt",
    "F368.Grammar.RunPacked.packed302_completion",
}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HEADER = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+([A-Za-z0-9_.'\s]+)$")
AXIOMS = re.compile(r"^'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checkout", type=pathlib.Path)
    parser.add_argument("build", type=pathlib.Path)
    parser.add_argument("lean")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--plan-only", action="store_true")
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    env = {"HOME": os.environ["HOME"], "PATH": os.environ["PATH"], "LEAN_PATH": str(build)}
    revision = subprocess.check_output(
        ["git", "-C", str(checkout), "rev-parse", "HEAD"], env=env, text=True
    ).strip()
    if revision != PIN:
        raise SystemExit(f"unexpected pin {revision}")
    # The pinned repository stores this source as a data blob. Reconstruct
    # only the imported module and verify its upstream published checksum.
    cover = checkout / "im-results/agent13-coverage/BB6Coverage.lean"
    payload = lzma.decompress(base64.b64decode(cover.with_suffix(".lean.xz.b64").read_bytes()))
    digest = hashlib.sha256(payload).hexdigest()
    if digest != "fbe453c5c170029885ba328bfdd9262600f918a8ce2371c60ecbb843897fd6bd":
        raise RuntimeError(f"unexpected BB6Coverage source digest: {digest}")
    cover.write_bytes(payload)
    idx = defaultdict(list)
    for p in checkout.rglob("*.lean"):
        qname = ".".join(p.relative_to(checkout).with_suffix("").parts)
        for key in {qname, p.stem}:
            idx[key].append(p)

    def imports(p):
        for line in p.read_text(encoding="utf-8").splitlines():
            if match := HEADER.match(line):
                for name in match[1].split():
                    if name.split(".")[0] not in {"Lean", "Init", "Std"}:
                        yield name

    graph = {}
    files = {}

    def visit(name, path=None):
        if name in graph:
            return
        if path is None:
            candidates = sorted(idx[name])
            if not candidates or len({p.read_bytes() for p in candidates}) != 1:
                raise RuntimeError(f"unresolved or ambiguous module {name}: {candidates}")
            path = candidates[0]
        files[name] = path
        graph[name] = sorted(set(imports(path)))
        for parent in graph[name]:
            visit(parent)

    for rel in ROOTS:
        path = checkout / rel
        visit(path.stem, path)

    receipt = {n: {"file": str(p.relative_to(checkout)),
                   "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
                   "imports": graph[n]} for n, p in sorted(files.items())}
    (build / "source-manifest.json").write_text(json.dumps({"pin": revision, "modules": receipt}, indent=2))
    print(f"pinned {revision}; {len(files)} local modules", flush=True)
    if args.plan_only:
        return

    def compile_one(name):
        obj = build.joinpath(*name.split(".")).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run([args.lean, "-o", str(obj), str(files[name])], cwd=checkout, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (build / (name + ".log")).write_text(proc.stdout)
        return name, proc.returncode, proc.stdout

    done, found = set(), {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as executor:
        waiting = set(graph)
        while waiting:
            ready = sorted(n for n in waiting if set(graph[n]) <= done)
            if not ready:
                raise RuntimeError(f"dependency cycle: {sorted(waiting)}")
            for future in concurrent.futures.as_completed(executor.submit(compile_one, n) for n in ready):
                name, code, output = future.result()
                print(f"{name}: {code}", flush=True)
                if output:
                    print(output, end="" if output.endswith("\n") else "\n", flush=True)
                if code:
                    raise SystemExit(f"compilation failed at {name}")
                for line in output.splitlines():
                    match = AXIOMS.match(line.strip())
                    if match and match[1] in TARGETS:
                        found[match[1]] = set((match[2] or "").split(", ")) - {""}
                done.add(name)
                waiting.remove(name)

    missing = TARGETS - found.keys()
    unexpected = {n: sorted(ax - STANDARD_AXIOMS) for n, ax in found.items() if ax - STANDARD_AXIOMS}
    if missing or unexpected:
        raise SystemExit(f"missing target audits {sorted(missing)}; unexpected axioms {unexpected}")
    print("Verified target axioms:", {n: sorted(v) for n, v in found.items()}, flush=True)


if __name__ == "__main__":
    main()
