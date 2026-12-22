#!/usr/bin/env python3
"""Optional Linux build warm-up for this release. Keep the pinned manifest.

Run 'lake exe cache get' for mathlib first. Run 'python3 -B prefill.py'
to warm the required TauCeti and project modules, then 'sh verify.sh'.
Lake owns the build, traces and final validation. Rerun to continue.
"""
import os
from pathlib import Path
import re
import subprocess
import time


HERE = Path(__file__).resolve().parent
LIB = Path(".lake/build/lib/lean")
# This release and its pinned TauCeti tree use one named import per line.
IMPORT = re.compile(
    r"^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?"
    r"([A-Za-z][A-Za-z_0-9]*(?:\.[A-Za-z_0-9]+)*)[ \t]*(?:--.*)?$", re.M)


def graph():
    if not (HERE / "Verify.lean").is_file() or not (HERE / "lake-manifest.json").is_file():
        raise SystemExit("Run from the unpacked proof directory with its original manifest")
    # Let Lake materialize missing locked packages and resolve their actual paths.
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_SRC_PATH"], text=True)
    roots = {Path(s).resolve() for s in paths.strip().split(os.pathsep) if s}

    def package(name):
        matches = [p for p in roots if (p / (name + ".lean")).is_file()]
        if len(matches) != 1:
            raise SystemExit(f"Cannot identify {name} on Lake's source path")
        return matches[0]

    tau = package("TauCeti")
    mathlib = package("Mathlib")
    local = {p.stem for p in HERE.glob("*.lean")}
    uses, outputs = {}, {}
    active, math = set(), set()

    def visit(n):
        if n in uses:
            return
        if n in active:
            raise SystemExit("Import cycle at " + n)
        active.add(n)
        root = tau if n.startswith("TauCeti.") else HERE
        rel = Path(*n.split("."))
        source = (root / rel.with_suffix(".lean")).read_text(encoding="utf-8")
        imports = set(IMPORT.findall(source))
        math.update(d for d in imports if d == "Mathlib" or d.startswith("Mathlib."))
        deps = {d for d in imports if d in local or d.startswith("TauCeti.")}
        for d in deps:
            visit(d)
        active.remove(n)
        uses[n] = deps  # After all prerequisites.
        outputs[n] = root / LIB / rel

    visit("Verify")
    # Avoid asking Lake to rebuild a cold mathlib underneath a single TauCeti request.
    for n in sorted(math):
        if not (mathlib / LIB / Path(*n.split(".")).with_suffix(".olean")).is_file():
            raise SystemExit(f"Missing {n}. Run 'lake exe cache get' or build mathlib first.")
    return uses, outputs


def memory_mib():
    available = next(int(line.split()[1]) * 1024 for line in
                     Path("/proc/meminfo").read_text().splitlines() if line.startswith("MemAvailable:"))
    # A container can see host MemAvailable while operating under a tighter
    # cgroup v2 memory limit. Include file cache here, then charge the shared
    # Lean mappings once when estimating the batch size.
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if not line.startswith("0::/") or ".." in Path(line[3:]).parts:
            continue
        base = Path("/sys/fs/cgroup")
        group = base / line[3:].lstrip("/")
        while group != base.parent:
            for limit in ("memory.high", "memory.max"):
                try:
                    cap = (group / limit).read_text().strip()
                    if cap == "max":
                        continue
                    current = int((group / "memory.current").read_text())
                    stats = dict(row.split() for row in (group / "memory.stat").read_text().splitlines())
                    cache = max(0, int(stats["file"]) - int(stats["shmem"]))
                    available = min(available, int(cap) - current + cache)
                except (FileNotFoundError, PermissionError):
                    pass
            group = group.parent
    return max(0, available // (1024 * 1024))


def main():
    os.chdir(HERE)
    for var in ("LEAN_PATH", "LEAN_SRC_PATH"):
        os.environ.pop(var, None)
    start = time.monotonic()
    uses, outputs = graph()

    def present(n):
        return all(outputs[n].with_suffix(ext).is_file() for ext in (".olean", ".trace"))

    # A missing prerequisite also puts its existing dependents back on
    # Lake's queue. An artifact's presence alone does not certify freshness.
    todo = set()
    for n, deps in uses.items():
        if not present(n) or not deps.isdisjoint(todo):
            todo.add(n)
    height = dict.fromkeys(uses, 1)
    for n in reversed(uses):
        for d in uses[n]:
            height[d] = max(height[d], 1 + height[n])
    tau = {n for n in uses if n.startswith("TauCeti.")}
    print(f"Verify imports {len(tau)} TauCeti and {len(uses) - len(tau)} project modules "
          f"(including Verify). {len(todo)} targets to request.", flush=True)
    while todo:
        ready = sorted((n for n in todo if uses[n].isdisjoint(todo)),
                       key=lambda n: (n not in tau, -height[n], n))
        if not ready:
            raise SystemExit("No buildable modules left in graph")
        available = memory_mib()
        # Measured full-project shared mappings reached 7198 MiB. Per-compiler
        # private pages plus page tables reached 526 MiB at p90, 1347 MiB peak.
        # Use the larger working set for shared data and allow for Lake and
        # outliers. This demand estimate cannot guarantee a build will fit.
        room = max(1, (available - 7198 - 1347) // 640)
        group = ready[:room]
        print(f"{time.monotonic() - start:.1f}s | {len(uses) - len(todo)}/{len(uses)}"
              f" | {len(tau & todo)} TauCeti pending | {available} MiB available"
              f" | requesting {len(group)} of {len(ready)} ready", flush=True)
        subprocess.run(["lake", "--fail-fast", "build", *("+" + n + ":olean" for n in group)],
                       check=True)
        missing = [n for n in group if not present(n)]
        if missing:
            raise SystemExit("Lake did not produce " + ", ".join(missing))
        todo.difference_update(group)
    print(f"Artifacts present for {len(uses)} modules. Run sh verify.sh to check the proof.",
          flush=True)


if __name__ == "__main__":
    main()
