# The average size of the 2-Selmer group of elliptic curves with two marked points

**Version 1 · Proposed proof & unconditional Lean 4 formalization · December 2026**

Justin Sublette with ChatGPT Astra 6.3 (Apeiros framework) · [Vector Mosaic](https://vmosaic.com)

**The limiting mean is exactly 12.** [Bhargava and Ho, Theorem 1.1(g)](https://arxiv.org/pdf/2207.03309v2#page=2) proved that the upper limit of the average size of the 2-Selmer group is at most 12 and [explained why they expected equality](https://arxiv.org/pdf/2207.03309v2#page=38). This release proves that the limit exists and equals **12**—over the full ordered integral family, over every nonempty fixed union of residue classes, and over squarefree discriminants.

**The Lean 4 formalization is completely unconditional.** The theorem `MarkedMean.solution : MarkedMean.Conclusion` in [lean/Solution.lean](lean/Solution.lean) proves the standalone Mathlib-only statement in [lean/Statement.lean](lean/Statement.lean) across **733 Lean modules** and **126,849 kernel declarations** using only the three standard axioms (`propext`, `Quot.sound`, `Classical.choice`), with **no external arithmetic, orbit-counting, or sieve hypotheses**. Both Lean 4.36.0 (`lake check`) and the independent Rust kernel Nanoda 0.4.17 accepted the identical exported proof stream (SHA-256 `af1f782d17868b1ac570bf2dfd737c2c5054bb07ae7b5b9b83e367c47bb6c1d2`).

[Detailed proof (19 pp.)](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/two-marked.pdf) · [Geometric supplement (15 pp.)](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/geometric-supplement.pdf) · [Combined referee edition (33 pp.)](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/referee.pdf) · [Illustrated intro (5 pp.)](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/why-twelve.pdf) · [All release files](https://github.com/Vector-Mosaic/mathematical-proofs/releases/tag/two-marked-selmer-v1) · [Research page](https://vmosaic.com/research/two-marked-selmer)

## The family and theorem

For an ordered integer quadruple $A=(a,b,r,s)\in\mathbb{Z}^4$, set $h=-r-s$ and consider the marked elliptic curve

$$
E_A\colon\quad y^2+(ax+b)y=(x-r)(x-s)(x-h),
$$

with marked points $(r,0)$ and $(s,0)$. Count every nonsingular integral label once in the height box

$$
|a|\le H,\qquad |b|\le H^3,\qquad \max(|r|,|s|,|r+s|)\le H^2,
$$

which is the cutoff $H^{12}$ in Bhargava and Ho's family $F_2$, retaining label multiplicities and nonminimal equations. The main checked theorems (`MarkedMean.solution`, `TwoMarked.article_results`, `TwoMarked.kummer_average`, and `TwoMarked.selmer_results`) establish:

1. **Finiteness:** $\operatorname{Sel}_2(E_A/\mathbb{Q})$ is finite for every nonsingular label $A$.
2. **Exact full-family average:** $\lim_{H\to\infty}\frac{1}{\#\mathcal{B}(H)}\sum_{A\in\mathcal{B}(H)}\#\operatorname{Sel}_2(E_A/\mathbb{Q}) = 12$.
3. **Congruence families:** The same limit **12** holds over every nonempty union of residue classes modulo any $m\ge 1$.
4. **Weighted tail & squarefree discriminants:** Power-saving weighted prime-square tails on witnessed congruence families, explicit $O(1/(Y\log Y))$ tail decay, and exact limiting mean **12** on squarefree discriminants.

Each individual 2-Selmer group has order a power of two (so no single curve has size 12). For almost all labels the two marked points span a 4-element subgroup; the remaining 8 classes on average arise from unmarked rational orbits. The result does not determine individual ranks, establish a positive proportion of rank-2 curves, or settle the Birch and Swinnerton-Dyer conjecture.

## Choose a starting point

| If you want to… | Start here |
| --- | --- |
| Understand the geometric idea quickly | [why-twelve.pdf](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/why-twelve.pdf) (5 pp.) and [examples.pdf](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/examples.pdf) (4 pp.) |
| Read the shortest written proof | [mean-short.pdf](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/mean-short.pdf) (10 pp.) |
| Read the self-contained proof matching the Lean strategy | [referee.pdf](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/referee.pdf) (33 pp., combining [two-marked.pdf](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/two-marked.pdf) and [geometric-supplement.pdf](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/geometric-supplement.pdf)) plus [flags-companion.pdf](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/flags-companion.pdf) |
| Inspect the standalone Lean statement | [lean/Statement.lean](lean/Statement.lean) (imports Mathlib alone) and [lean/Solution.lean](lean/Solution.lean) |
| Inspect Lean + Nanoda verification transcripts | [VERIFICATION.md](VERIFICATION.md), [verification/statements.txt](verification/statements.txt), and [verification/kernels.txt](verification/kernels.txt) |
| Run the exact Python identity and margin checks | [computations/formal/verify.py](computations/formal/verify.py) and [computations/reading/](computations/reading/) |

## Repository layout

- `lean/` — Complete 733-module Lean 4.36.0 Lake project (`TwoMarkedSieve`), pinned to Mathlib `fc4f59e5` and TauCeti `d91980bd`, with `Statement.lean`, `Solution.lean`, `CheckMain.lean`, `Verify.lean`, `ProofAudit.lean`, `verify.sh`, `prefill.py`, and `recheck.py`.
- `verification/` — Recorded Lean `#audit_theorem` statement output, Lean + Nanoda 0.4.17 dual-kernel replay transcript (`126,849` declarations), and clean source build log.
- `manuscript/` — Complete LaTeX and figure sources (`rebuild.py`, `why-twelve.py`, and `formal-edition/`) for all seven release PDFs.
- `shortcuts/` — Eight standalone Lean 4 helper lemmas supporting the shorter written proof exposition.
- `computations/` — Standard-library Python 3.10+ exact polynomial, finite-field, dual-flag, local-multiplicity, and exponent-margin checks (`formal/` and `reading/`).
- `guide/` — Source files for the Lean declaration dependency graph (`Dependencies.lean`).

## Quick reproduction

Run the exact arithmetic checks (Python 3.10+, standard library only):

```sh
cd two-marked-selmer/computations/formal && python3 -B verify.py
cd ../reading && python3 -B three_sizes.py && python3 -B one_curve.py && python3 -B new_arguments.py && python3 -B examples.py
```

Build and check the Lean 4.36.0 proof from source (retaining `lean/lake-manifest.json`):

```sh
cd two-marked-selmer/lean
lake exe cache get
python3 -B prefill.py   # optional memory-aware warmup on Linux
sh verify.sh
```

See [VERIFICATION.md](VERIFICATION.md) for full build instructions, kernel replay details, and checksum verification, and [DEPENDENCIES.md](DEPENDENCIES.md) for all mathematical and software dependencies.

## Attribution and review

Justin Sublette directed the research and built the Apeiros framework. ChatGPT Astra 6.3 agents developed the mathematical arguments and prepared the manuscripts, Lean formalization, and computational checks. Kernel acceptance verifies the formal Lean statements and proof terms; assessing mathematical correspondence to the classical question, exposition, and priority remains open to independent external review. Please [open an issue](https://github.com/Vector-Mosaic/mathematical-proofs/issues) referencing `two-marked-selmer-v1` with any objection, discrepancy, or prior-art reference.
