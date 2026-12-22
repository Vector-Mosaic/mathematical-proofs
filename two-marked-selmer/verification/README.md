# What the proof checks establish

**Result.** Both Lean’s kernel and the independent Rust implementation Nanoda accepted the exported terms for all eleven [selected theorems](../lean/roots.txt). The export contains 126,849 declarations with dependencies. Its entire axiom inventory is `propext`, `Quot.sound` and `Classical.choice`, the standard principles for propositional extensionality, quotients and classical choice. There is no admitted arithmetic, orbit-counting or sieve hypothesis.

## Read the theorem before the logs

1. [Statement.lean](../lean/Statement.lean) fixes the curve and the measure on ordered integer labels. Its last definition, `MarkedMean.Conclusion`, asks for finiteness, a limit over real heights and the same limit with restricted numerator and denominator. The finiteness clause matters because Lean's `Nat.card` is zero on an infinite type.
2. Its Selmer classes are continuous two-torsion cocycles. Local restrictions must be coboundaries in the full point group at the real place and every finite prime for every embedding. Global equivalence allows only two-torsion coboundaries. [Solution.lean](../lean/Solution.lean) identifies the quotient and boxes with those used in the count, and proves `MarkedMean.solution`.
3. [SelmerCanonical.lean](../lean/SelmerCanonical.lean) identifies the counted group with the subgroup of first Galois cohomology cut out by local Kummer images. [KummerMean.lean](../lean/KummerMean.lean) gives the mean directly for that subgroup. [SelmerEmbedding.lean](../lean/SelmerEmbedding.lean) treats the choices of embedding.
4. [Mean.lean](../lean/Mean.lean) closes the counting argument. [Article.lean](../lean/Article.lean) and [SelmerTail.lean](../lean/SelmerTail.lean) supply real height, local restrictions and tail results. The additive weight 16 in the auxiliary sieve accounts for the factor 28 in `article_results`. For the Selmer weight alone, `selmer_results` gives the factor 12.
5. [CheckMain.lean](../lean/CheckMain.lean) and [Verify.lean](../lean/Verify.lean) check five closed theorems against explicit targets. [ProofAudit.lean](../lean/ProofAudit.lean) compares the full types by kernel definitional equality, checks the proof body and inspects transitive axioms. Quantifiers and conditions within the proposition are part of its mathematical scope. It rejects a leading argument that would make a complete result conditional.

The main result and the stated corollaries have checked proofs. The paper sometimes chooses a shorter argument, for example in §7, or retains sharper intermediate exponents, for example in §§9–11. The companion gives the elementary strategy used for §7. Appendix C and the [reading guide](../reader.html#guide) identify differences. Kernel acceptance applies to the displayed Lean types and their definitions. It does not certify every line of the exposition, assess novelty or supply external peer review.

## Build the source

Use Git, Lean’s toolchain manager and the supplied [manifest](../lean/lake-manifest.json). The toolchain is Lean 4.36.0. The two direct dependencies are [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and [Tau Ceti at d91980bd](https://github.com/TauCetiProject/TauCeti/commit/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). Use a fresh extraction. The following paths start in the folder that contains `reader.html`.

```sh
cd lean
lake exe cache get
python3 -B prefill.py
sh verify.sh
```

Lake can also build directly through [verify.sh](../lean/verify.sh). Without the cache it may need to build Mathlib. [prefill.py](../lean/prefill.py) is an optional Linux helper for a populated Mathlib cache. It schedules dependency-ready modules by available memory, prints completed and pending counts, and leaves checking to Lake. Its memory estimate is approximate. After an interruption, repeat the last two commands in the same directory. Completed Lake artifacts can be reused. Always finish with `sh verify.sh`, even if the helper sees all modules.

Read the explicit checks and the axiom reports. The [statement transcript](statements.txt) contains the final CheckMain and Verify excerpts. Lake may separately suggest migration to the module system. The supplied package treats Lean compiler warnings in the project as errors.

For an additional check from the built `lean/` directory on Linux, use `python3 -I recheck.py`. It exports the named proofs and checks the resulting terms with both kernels. See [replay instructions](../lean/recheck.md) for the toolchain, sandbox, stack and temporary disk requirements.

## Replay the supplied export without compiling the project

The optional `two-marked-kernel.ndjson.zst` is distributed separately. Keep it next to the extracted `two-marked/` directory. It is not needed for a source build. The compressed file is 254,191,456 bytes. Decompression gives 1,719,303,582 bytes. The checker makes its own private working copy, so allow several GiB of free space. Use the pinned tools, Python 3.10+ and Zstandard on Linux. Run the following from the parent of `two-marked/`, with a new destination for the uncompressed file.

```sh
set -e
echo 'c51d728eb9180afcdbf9004cfe2196aa977619c40f8207516b79520819a59c7c  two-marked-kernel.ndjson.zst' | sha256sum -c -
zstd -d two-marked-kernel.ndjson.zst -o two-marked-kernel.ndjson
cd two-marked/lean
python3 -I recheck.py --from-export ../../two-marked-kernel.ndjson \
  --sha256 af1f782d17868b1ac570bf2dfd737c2c5054bb07ae7b5b9b83e367c47bb6c1d2
```

The script checks the digest, theorem names, declarations and axiom inventory. A successful run ends with `Export accepted by Lean and Nanoda` and the digest. The [kernel transcript](kernels.txt) includes the theorem types printed by Nanoda with proof bodies suppressed in the display. The export contains the full proof terms. A checksum establishes the identity of bytes only. Use the source build to establish their relationship to the project.

## What was run for this copy

On x86-64 Linux, both builds started without project objects. The first used prebuilt library artifacts. The second compiled all 917 imported Tau Ceti modules and all 733 project modules from source using a pinned Mathlib cache. The second build was deliberately interrupted and resumed with 127 completed modules. The resumed build took 13 min 45 s plus 8 s for final checks. The dependency revisions were checked against the ten Git commits in the manifest. The builds used local dependency sources with network access disabled. Fetching the full dependency tree from an empty machine over the internet was not part of this test.

The two exports were compared byte for byte. The independently generated local declaration graphs also had identical SHA-256 digests. Lean took 434 s and Nanoda 238 s to replay the common export. These timings describe the verification machine. They are not requirements or promises for another system. The [build excerpts](build.txt) preserve the identification, progress and comparison outputs.

The [finite computations](../checks/README.md) are a separate check of selected identities and examples. The proof terms do not rely on their results.
