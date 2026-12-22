#!/usr/bin/env python3
"""Replay this release's theorem roots with Lean and Nanoda on Linux."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import time

# Independent coverage check on roots.txt. Its order determines the export order.
REQUIRED = {
    "TwoMarked.exact_average",
    "TwoMarked.weighted_prime_tail",
    "TwoMarked.article_results",
    "TwoMarked.kummer_average",
    "TwoMarked.manuscript_box",
    "TwoMarked.Selmer.mem_canonicalSelmer",
    "TwoMarked.Selmer.everywhere_iff_all_embeddings",
    "TwoMarked.Selmer.everywhere_iff_kummer_images",
    "TwoMarked.Selmer.canonicalEquiv_mk",
    "TwoMarked.selmer_results",
    "MarkedMean.solution",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
META = {
    "exporter": {"name": "lean4export", "version": "3.1.0"},
    "format": {"version": "3.1.0"},
    "lean": {"version": "4.36.0", "githash": "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"},
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def log(message):
    print(message, flush=True)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def roots():
    lines = Path(__file__).with_name("roots.txt").read_text(encoding="utf-8").splitlines()
    selected = [s.strip() for s in lines if s.strip()]
    require(len(selected) == len(REQUIRED) and set(selected) == REQUIRED,
            "roots.txt must contain each of this release's theorem names exactly once")
    return selected


def unique_object(fields):
    obj = dict(fields)
    require(len(obj) == len(fields), "duplicate JSON key")
    return obj


def nat(x):
    return type(x) is int and x >= 0


def inventory(path, selected):
    """Check the root declarations and axiom inventory, leaving term checking to the kernels."""
    # A single name component containing a dot is different from a namespace.
    wanted = {tuple(t.split(".")): t for t in selected}
    legal = {tuple(t.split(".")): t for t in AXIOMS}
    found, axioms, declarations = set(), set(), set()
    names = [()]  # Anonymous name at index 0.
    exprs = 0

    def lookup(index):
        require(nat(index) and index < len(names), "bad name index")
        return names[index]

    def register(kind, rec):
        name = lookup(rec["name"])
        require(name and name not in declarations, "missing or duplicate declaration")
        declarations.add(name)
        if kind == "axiom":
            require(name in legal and rec["isUnsafe"] is False, f"unexpected axiom {name}")
            axioms.add(legal[name])
        if name in wanted:
            require(kind == "thm" and all(nat(rec[k]) and rec[k] < exprs for k in ("type", "value")),
                    f"no proof record for {wanted[name]}")
            found.add(wanted[name])

    decode = json.JSONDecoder(object_pairs_hook=unique_object).decode
    total = path.stat().st_size
    scanned = 0
    step = 256 * 1024 * 1024
    report_at = step
    with path.open("rb") as f:
        header = f.readline()
        require(header and decode(header.decode()) == {"meta": META}, "missing or unexpected export header")
        scanned += len(header)
        for raw in f:
            scanned += len(raw)
            if scanned >= report_at:
                log(f"Reading declaration inventory {scanned:,} / {total:,} bytes")
                report_at += step
            r = decode(raw.decode())
            if len(r) == 2 and "ie" in r:
                require(nat(r["ie"]) and r["ie"] == exprs, "bad expression sequence")
                exprs += 1
            elif len(r) == 2 and "il" in r:
                continue
            elif len(r) == 2 and "in" in r:
                require(nat(r["in"]) and r["in"] == len(names), "bad name sequence")
                if "str" in r:
                    data = r["str"]
                    part = data["str"]
                    require(isinstance(part, str), "bad string component")
                else:
                    data = r["num"]
                    part = data["i"]
                    require(nat(part), "bad numeric component")
                names.append(lookup(data["pre"]) + (part,))
            else:
                require(len(r) == 1, "invalid declaration row")
                kind, value = next(iter(r.items()))
                if kind == "inductive":
                    for group in ("types", "ctors", "recs"):
                        for rec in value[group]:
                            register(group, rec)
                else:
                    require(kind in {"def", "opaque", "thm", "axiom", "quot"}, "unknown record")
                    register(kind, value)
    require(found == set(selected), f"missing theorem records {sorted(set(selected) - found)}")
    require(axioms == AXIOMS, f"unexpected axiom inventory {sorted(axioms)}")
    log(f"Found {len(found)} named theorems among {len(declarations):,} declarations")
    log("Axioms in file: " + ", ".join(sorted(axioms)))
    return len(declarations)


def run(label, args, env, cwd, output=None):
    log(f"Starting {label}")
    start = time.monotonic()
    p = subprocess.run(args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
                       stdout=output or subprocess.PIPE, stderr=subprocess.PIPE)
    report = (p.stdout or b"").decode()
    diag = p.stderr.decode(errors="replace")
    if diag:
        print(diag, end="", file=sys.stderr, flush=True)
    if output is None and label != "toolchain lookup":
        log(report.rstrip())
    require(p.returncode == 0, f"{label} failed with status {p.returncode}")
    require(not re.search(r"panic|uncaught exception", report + diag, re.I),
            f"{label} reported an exception despite its zero exit code")
    log(f"Finished {label} in {time.monotonic() - start:.1f} s")
    return report


def check_lean(binary, env, scratch, proof):
    report = run("Lean replay", [binary, "check", f"--from-export={proof}"], env, scratch)
    lines = report.splitlines()
    require("Lean default kernel accepts the solution" in lines, "no Lean acceptance")
    prefix = "Uses axioms: "
    deps = [line for line in lines if line.startswith("Uses ")]
    require(len(deps) == 1 and deps[0].startswith(prefix)
            and sorted(deps[0][len(prefix):].split(", ")) == sorted(AXIOMS),
            "missing or unexpected Lean axiom report")


def check_nanoda(binary, env, scratch, proof, selected, count):
    # The worker threads in the bundled release have fixed stacks. The serial
    # path uses the main thread's stack, whose soft limit can be raised here.
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    minimum = 512 * 1024 * 1024
    if soft != resource.RLIM_INFINITY and soft < minimum:
        require(hard == resource.RLIM_INFINITY or hard >= minimum,
                "Nanoda needs a hard stack limit of at least 512 MiB")
        resource.setrlimit(resource.RLIMIT_STACK, (minimum, hard))
    config = scratch / "nanoda.json"
    config.write_text(json.dumps({
        "export_file_path": str(proof), "use_stdin": False, "num_threads": 1,
        "permitted_axioms": sorted(AXIOMS), "unpermitted_axiom_hard_error": True,
        "unsafe_permit_all_axioms": False, "nat_extension": True, "string_extension": True,
        "pp_declars": selected, "pp_to_stdout": True, "pp_options": {"proofs": False},
        "print_success_message": True,
    }), encoding="utf-8")
    report = run("Nanoda replay", [binary, config], env, scratch)
    confirmed = re.findall(r"^Checked (\d+) declarations with no errors$", report, re.M)
    require(confirmed == [str(count)], "missing or mismatched Nanoda declaration count")
    for kind, group in [("theorem", selected), ("axiom", AXIOMS)]:
        for name in group:
            require(re.search(r"^" + kind + " " + re.escape(name) + r"(?=\s|\.\{)", report, re.M),
                    f"missing Nanoda readback for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--export-only", type=Path, metavar="FILE", help="create a new file, without replay")
    mode.add_argument("--from-export", type=Path, metavar="FILE", help="use an existing export with --sha256")
    parser.add_argument("--sha256", metavar="HEX", help="expected digest of the supplied export")
    parser.add_argument("--skip-nanoda", action="store_true", help="explicitly request Lean replay alone")
    args = parser.parse_args()
    if bool(args.from_export) != (args.sha256 is not None) or (
            args.sha256 is not None and not re.fullmatch("[a-fA-F0-9]{64}", args.sha256)):
        parser.error("--from-export and a 64-digit --sha256 must be used together")
    if args.export_only and args.skip_nanoda:
        parser.error("--export-only does not run either kernel")
    require(sys.platform.startswith("linux"), "this script targets Linux")
    selected = roots()
    log("Selected roots: " + ", ".join(selected))
    project = Path.cwd()
    if not args.from_export:
        require((project / "Verify.lean").is_file(), "run in lean/ after sh verify.sh")
        require((project / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
                "expected Lean 4.36.0")
    os.umask(0o077)
    env = os.environ.copy()
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_CHECK_EXPORT"):
        env.pop(var, None)
    prefix = run("toolchain lookup", ["lean", "--print-prefix"], env, project).strip()
    tools = Path(prefix) / "bin"
    require(tools.is_absolute() and (tools / "lake").is_file(), "cannot find Lean's toolchain directory")
    env["PATH"] = str(tools) + os.pathsep + env.get("PATH", os.defpath)
    nanoda = tools / "nanoda_bin"
    if not args.export_only and not args.skip_nanoda:
        require(nanoda.is_file(), "missing bundled nanoda_bin (use --skip-nanoda for Lean only)")
    if args.skip_nanoda:
        log("Nanoda SKIPPED by request. Only Lean will check the proofs.")
    if args.export_only:
        require(not args.export_only.exists(), "destination already exists")
    parent = args.export_only.absolute().parent if args.export_only else None
    with tempfile.TemporaryDirectory(prefix="theorem-replay-", dir=parent) as tmp:
        scratch = Path(tmp).resolve()
        proof = scratch / "proof.ndjson"
        if args.from_export:
            require(args.from_export.is_file(), "export must be a regular file")
            shutil.copyfile(args.from_export, proof)
        else:
            with proof.open("xb") as f:
                run("theorem export", [tools / "lake", "env", tools / "leanexport",
                                      "Verify", "--", *selected], env, project, f)
        proof.chmod(0o400)
        sha = digest(proof)
        log(f"Export {proof.stat().st_size:,} bytes, SHA-256 {sha}")
        if args.from_export:
            require(sha == args.sha256.lower(), "export digest mismatch")
        count = inventory(proof, selected)
        if args.export_only:
            os.link(proof, args.export_only)
            log(f"EXPORT ONLY. Created {args.export_only}. No kernel has checked this file.")
            return
        clean = {"HOME": str(scratch), "PATH": env["PATH"], "LANG": "C.UTF-8"}
        check_lean(tools / "lake", clean, scratch, proof)
        require(digest(proof) == sha, "file changed during Lean replay")
        if not args.skip_nanoda:
            check_nanoda(nanoda, clean, scratch, proof, selected, count)
            require(digest(proof) == sha, "file changed during Nanoda replay")
        outcome = "Lean only (Nanoda SKIPPED)" if args.skip_nanoda else "Lean and Nanoda"
        log(f"Export accepted by {outcome}. SHA-256 {sha}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, IndexError, TypeError) as exc:
        sys.exit(f"Recheck failed: {exc}")
