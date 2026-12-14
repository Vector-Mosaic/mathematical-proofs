#!/usr/bin/env python3
"""Inventory the selected declarations in a Lean 4.36 leanexport stream.

Run with Python 3.10 or newer. This is a completeness check for the export
from the pinned toolchain. It neither interprets proof terms nor replaces
a kernel. Run the proof checker on the same file, as described in Checks.md.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys


AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DEFINITIONS = {
    "PrimeTwists.Marked11.parameter",
    "PrimeTwists.Congruent.param32",
    "PrimeTwists.Elliptic.Specialize.IntegralFamily.fibre",
}
KINDS = ("axiom", "def", "opaque", "thm", "inductive")
# The pinned exporter's compact serialization puts these keys first.
PREFIXES = tuple(('{"' + k + '":').encode() for k in ("in", *KINDS))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def safe(value):
    if isinstance(value, list):
        for entry in value:
            safe(entry)
    elif isinstance(value, dict):
        for key, elem in value.items():
            if key == "safety":
                require(elem == "safe", "unsafe or partial definition")
            elif key in ("isUnsafe", "isPartial"):
                require(elem is False, "unsafe or partial declaration")
            elif isinstance(elem, (list, dict)):
                safe(elem)


def inspect(path):
    base = Path(__file__).resolve().parent
    data = (base / "Proof" / "theorems.txt").read_bytes()
    require(sha256(data).hexdigest() ==
            "ab5c4b9fa693bc5d01764e8ffc5cfbe98a8388720a2709d09cb62a6bec964c7b",
            "unexpected list of roots")
    roots = set(data.decode("utf-8").splitlines())
    require(len(roots) == 116 and DEFINITIONS <= roots, "unexpected roots")
    remaining = {tuple(n.split(".")) for n in roots}
    allowed = {tuple(n.split(".")) for n in AXIOMS}
    names = {0: ()}
    counts = Counter()
    digest = sha256()
    seen = set()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["format"]["version"] == "3.1.0" and meta["lean"]["version"] == "4.36.0",
                "expected Lean 4.36.0 and export format 3.1.0")
        for line in stream:
            digest.update(line)
            if not line.startswith(PREFIXES):
                continue  # Terms, levels and other records are for the kernel.
            obj = json.loads(line)
            if "in" in obj:
                i = obj["in"]
                require(i not in names, "duplicate name index")
                part = obj["str"] if "str" in obj else obj["num"]
                component = part["str"] if "str" in part else part["i"]
                names[i] = names[part["pre"]] + (component,)
                continue
            kind = next(iter(obj))
            counts[kind] += 1
            decl = obj[kind]
            safe(decl)
            if kind == "inductive":
                continue
            name = names[decl["name"]]
            require(name not in seen, "duplicate declaration")
            seen.add(name)
            if kind == "axiom":
                require(name in allowed, f"unexpected axiom {name}")
                continue
            require(type(decl.get("value")) is int, "missing body")
            if name in remaining:
                expected = "def" if ".".join(name) in DEFINITIONS else "thm"
                require(kind == expected, f"wrong declaration kind for {name}")
                remaining.remove(name)
    require(not remaining, f"missing {len(remaining)} selected entries")
    require(allowed <= seen, "missing expected axioms")
    print("Found all 113 theorems and 3 definitions.")
    print("Axioms", ", ".join(sorted(AXIOMS)))
    print("Declaration records including dependencies", dict(counts))
    print("SHA-256", digest.hexdigest())
    print("Run a kernel on this export and inspect the types and hypotheses.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 inventory.py roots.ndjson")
    try:
        inspect(Path(sys.argv[1]))
    except (OSError, ValueError, KeyError, TypeError) as err:
        sys.exit(f"Export inventory failed: {err}")
