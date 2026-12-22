# Verification guide · Two-marked 2-Selmer mean (v1)

## What the formal checks establish

Both Lean 4.36.0's kernel (`lake check`) and the independent Rust kernel **Nanoda 0.4.17** accepted the identical exported proof stream for all **11 selected theorem roots** listed in [lean/roots.txt](lean/roots.txt):

- **Checked declarations:** `126,849` declarations (with transitive dependencies)
- **Entire axiom inventory:** `propext`, `Quot.sound`, `Classical.choice` only
- **External arithmetic, orbit-counting, or sieve hypotheses:** **None**
- **Export SHA-256:** `af1f782d17868b1ac570bf2dfd737c2c5054bb07ae7b5b9b83e367c47bb6c1d2` (`1,719,303,582` bytes uncompressed)

## Read the formal statement before the logs

1. **[lean/Statement.lean](lean/Statement.lean)** imports `Mathlib` alone and defines `MarkedMean.curve`, `MarkedMean.box`, the continuous 2-torsion Galois cocycle description of `MarkedMean.Sel₂`, `MarkedMean.mean`, and `MarkedMean.Conclusion`. The explicit finiteness clause (`Finite (Sel₂ A)`) guarantees that Lean's `Nat.card` is never evaluated on an infinite type.
2. **[lean/Solution.lean](lean/Solution.lean)** identifies that standalone quotient and box with the counted orbit model and proves `MarkedMean.solution : MarkedMean.Conclusion`.
3. **[lean/SelmerCanonical.lean](lean/SelmerCanonical.lean)** and **[lean/KummerMean.lean](lean/KummerMean.lean)** identify the counted group with the subgroup of $H^1(\mathbb{Q}, E[2])$ cut out by local Kummer images at $\mathbb{R}$ and every $\mathbb{Q}_p$, and prove the mean directly for that subgroup (`TwoMarked.kummer_average`).
4. **[lean/Article.lean](lean/Article.lean)** and **[lean/SelmerTail.lean](lean/SelmerTail.lean)** prove the weighted prime-square tail bounds, $O(1/(Y\log Y))$ tail decay, large local families, and exact mean **12** on squarefree discriminants (`TwoMarked.article_results` and `TwoMarked.selmer_results`).
5. **[lean/CheckMain.lean](lean/CheckMain.lean)** and **[lean/Verify.lean](lean/Verify.lean)** run **[lean/ProofAudit.lean](lean/ProofAudit.lean)** (`#audit_theorem`), which checks full kernel definitional equality against explicit targets, inspects the proof body, verifies transitive axioms, and rejects any leading parameter that would turn a closed theorem into a conditional implication.

Full recorded transcripts live in [verification/statements.txt](verification/statements.txt), [verification/kernels.txt](verification/kernels.txt), and [verification/build.txt](verification/build.txt).

## Build and verify from source

Requirements: Git, `elan` / Lean 4.36.0 (`lean/lean-toolchain`), and Python 3.10+. Preserve the pinned revisions in [lean/lake-manifest.json](lean/lake-manifest.json) (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and TauCeti `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`); do not run `lake update`.

```sh
cd two-marked-selmer/lean
lake exe cache get
python3 -B prefill.py   # optional memory-aware warmup on Linux
sh verify.sh
```

`verify.sh` builds the 733-module project with `-DwarningAsError=true` and runs `CheckMain.lean` and `Verify.lean`. To export the proof terms and run dual-kernel verification (Lean `lake check` + Nanoda) locally on Linux, see [lean/recheck.md](lean/recheck.md) and run `python3 -I recheck.py` from `lean/`.

## Recorded clean-build evidence

On x86-64 Linux, two clean builds were performed from empty project objects—the second compiling all 917 imported TauCeti modules and all 733 project modules from source against the pinned Mathlib cache (including an intentional interruption/resumption test). Both builds produced byte-identical `1,719,303,582`-byte exports (`af1f782d17868b1ac570bf2dfd737c2c5054bb07ae7b5b9b83e367c47bb6c1d2`) and identical declaration graph SHA-256 digests (`ba5d5b2fe67380105e0725fd0ed4c93c5f619448024f177380aecd9baa9d58a0`). Replay took `433.9 s` in Lean's kernel and `237.6 s` in Nanoda 0.4.17.

## Run the exact Python checks

The standalone Python scripts use only the standard library and exit non-zero on any failure (none is a premise of the Lean proof):

```sh
cd two-marked-selmer/computations/formal
python3 -B verify.py

cd ../reading
python3 -B three_sizes.py
python3 -B one_curve.py
python3 -B new_arguments.py
python3 -B examples.py
```

## Rebuild the PDFs

With Tectonic 0.17.0 and Python (`reportlab` for `why-twelve.py`):

```sh
cd two-marked-selmer/manuscript
python3 -B rebuild.py /tmp/two-marked-pdfs
(cd formal-edition && tectonic --untrusted --outdir /tmp/two-marked-pdfs flags.tex)
```
