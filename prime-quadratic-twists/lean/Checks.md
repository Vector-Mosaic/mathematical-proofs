# Checking the Lean proofs

The complete argument is [Verified.lean](Proof/Verified.lean). Its outputs include 113 theorems and three definitions selected in [theorems.txt](Proof/theorems.txt). See [the source guide](README.md) for the theorem names, hypotheses, signs and inputs for the examples.

## Build and print the statements

The archive uses [Lean 4.36.0](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). The checked-in [manifest](lake-manifest.json) pins all ten direct and transitive packages. Keep those revisions for a reproduction. Updating the packages changes the experiment.

From the extracted project root on Linux, with the toolchain available, first verify the distribution and then build the full target.

```sh
sha256sum -c --quiet SHA256SUMS
lake build +Verified:olean
lake env lean Check.lean
lake env lean Proof/Verified.lean
```

The build needs Git and access to the public packages or their exact local checkouts. `lake exe cache get` can fetch precompiled mathlib modules when available. The source tree includes no dependency cache. The complete check is substantial. Our Linux x86-64 verification environment had approximately 28 GiB of RAM. We used incremental Lake targets with concurrency adjusted to the observed memory use. One imported file alone used over 9 GiB of private memory on the first build. Allow tens of gigabytes of disk space for dependencies and build products. If parallel builds exceed available memory, restart the same build with fewer concurrent Lean tasks, for example `LEAN_NUM_THREADS=1 lake build +Verified:olean`. Lake reuses completed modules. The default library target `PrimeTwists` checks the smaller core. It leaves several inputs separate. The complete results, including the examples, require the explicit `+Verified:olean` target above.

[Check.lean](Check.lean) is a short, separate statement check. It spells out the signed count using the actual series, functional equation, rational points and Tate–Shafarevich group. It also checks counts for two specific equations written out by their coefficients. Only the first example takes the two hypotheses. The three examples reuse the project’s proofs.

Lake prints numerous warnings. Most come from the ported representation proof, including deprecation, module-system and linter messages. Our run completed without errors. Keep the exit status when redirecting a long build log. A compilation warning has a different meaning from a proof that uses `sorryAx`. No selected result depends on `sorryAx`.

Read the types in the output, especially those of `silverman_simultaneous`, `prescribed_equation`, `silverman_one_place`, `congruent_finite` and `eleven_finite`. The two general hypotheses are arguments to theorem terms. The axiom report concerns the proof of the implication. For the two example theorems, inspect the absence of those arguments and the curves and congruences in the conclusion.

## Identify the source

The project contains 3,952 Lean sources. There are 146 files of the core, 568 in `Proof/`, 3,237 in `Representation/` and the separate `Check.lean`. On Linux the digest of the following sorted list of hashes identifies the sources independently of the prose and build products.

```sh
find ./Check.lean ./PrimeTwists.lean ./PrimeTwists ./Proof ./Representation -type f -name '*.lean' -print0 |
  LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
sha256sum Proof/theorems.txt
```

Expected digests, in order

```text
a4cc84f9c8572deeef13638fc23b7db348873618b4426402fc36819a8c71c1ef
ab5c4b9fa693bc5d01764e8ffc5cfbe98a8388720a2709d09cb62a6bec964c7b
```

The complete source record and licenses for adapted third-party material are in [the representation notes](Representation/PORTING.md) and [the period notes](Proof/TAUCETI.md).

## Optional export and independent kernel check

After building, use the Linux x86-64 toolchain's command-line tools. Work in a clean build directory at the root of the extracted project with enough free space for a further 6.2 GB export. The following checks all the roots in one run. Quoted shell array expansion preserves each name.

```bash
set -euo pipefail
mapfile -t roots < Proof/theorems.txt
test "${#roots[@]}" -eq 116
lake env leanexport Verified -- "${roots[@]}" > roots.ndjson
python3 -IB inventory.py roots.ndjson
```

[inventory.py](inventory.py) reads the pinned exporter's format, checks that every selected declaration is present with the expected kind, checks for bodies and unexpected axioms and prints the digest. It uses Python 3.10 or later and the standard library. It scans declaration records and ignores proof terms. A checker can accept a valid fragment that omits the statement of interest. Conversely, passing the inventory alone says nothing about type correctness.

For Nanoda, an independent checker written in Rust, first write a configuration with the absolute path to the export. This uses the Python standard library.

```sh
python3 - <<'PY'
import json
from pathlib import Path
config = {
    "use_stdin": False,
    "export_file_path": str(Path("roots.ndjson").resolve(strict=True)),
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "num_threads": 19,
    "nat_extension": True,
    "string_extension": True
}
Path("nanoda.json").write_text(json.dumps(config) + "\n")
PY
MALLOC_ARENA_MAX=6 lake env nanoda_bin nanoda.json
```

Run memory-intensive checks separately. On our machine the export took about six minutes and peaked at 15.7 GiB. The successful Nanoda check ran for 312 seconds and peaked at 21.0 GiB. The variable above controls glibc's memory arenas. The thread count is for reproducing this run. A smaller value can reduce simultaneous memory use. Neither sets a mathematical parameter.

Another option in the same toolchain is `lake env leanchecker --from-export roots.ndjson`. Allow substantial time for this command. Its input is the textual export. Lean's type checking during a build uses the compiled dependencies directly.

## Recorded results

* Lake built the full target. We rebuilt the project modules against the pinned dependencies and imported representation library, then rebuilt the affected modules after adding the final statements for arbitrary Weierstrass equations. The separate statement check in `Check.lean` compiled. Lean's `leanchecker` also replayed the declarations of `FCRanks`, `OnEquation`, `Verified` and the TauCeti module on isogeny invariance of the L-function against their imports.
* All 116 named entries were present with bodies in the export. Each entry's printed axiom report contained exactly `propext`, `Classical.choice` and `Quot.sound`. The export includes 204,790 theorem records **counting all dependencies**, 38,005 definitions, 2,156 inductive blocks, three opaque declarations and three axioms. All theorem, definition and opaque records had bodies. The definition safety flags were `safe` and every `isUnsafe` flag was false.
* The 6,148,631,338-byte export had SHA-256 `5e930e79395cff10114106356df93a5dbed52982a44d087c7d6ef1d1f2964bb7`. This identifies the particular proof graph checked. Ordering can change across builds. Compare the source digest, declared types and axiom reports when checking a different export.
* Nanoda accepted the full export for all 116 entries and their dependencies. The inventory check found all 116 entries in the full export and rejected a well-formed prefix from which they were missing. In a control Nanoda accepted the original prefix through the first theorem and rejected the prefix with that theorem's proof replaced by its type.

The ten dependency checkouts were compared with the revisions in the manifest. The builds use pinned dependencies and incremental compilation. The checks cannot establish the two classical inputs, the intended interpretation of every definition, the correctness of the prose, or a claim to priority.
