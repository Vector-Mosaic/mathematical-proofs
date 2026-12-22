# Mathematical proofs

Research papers, Lean 4 formalizations and reproducible calculations from [Vector Mosaic](https://vmosaic.com). Each project documents the mathematical statement, what its formal proof establishes, and which assumptions (if any) remain outside the formalization.

[MITNC-1.0 for new work and licensing for version 3](#licensing)

## The average size of the 2-Selmer group of elliptic curves with two marked points

**Version 1 · Unconditional Lean 4 + Nanoda verified · December 2026**

Justin Sublette with ChatGPT Astra 6.3 (Apeiros framework)

[Bhargava and Ho, Theorem 1.1(g)](https://arxiv.org/pdf/2207.03309v2#page=2) proved that the upper limit of the average size of the 2-Selmer group in their two-marked family $y^2+(ax+b)y=(x-r)(x-s)(x+r+s)$ over $\mathbb{Q}$ is at most 12. We prove that the limit exists and equals **12**—over the full ordered integral family, over every nonempty fixed union of residue classes, and over squarefree discriminants.

**The Lean 4 formalization is completely unconditional.** The theorem `MarkedMean.solution : MarkedMean.Conclusion` is checked across **733 Lean modules** and **126,849 kernel declarations** by both Lean 4.36.0 (`lake check`) and the independent Rust kernel Nanoda 0.4.17, using only `propext`, `Quot.sound`, and `Classical.choice` with **no external arithmetic, orbit-counting, or sieve hypotheses**.

[Read the paper (19 pp.)](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/two-marked.pdf) · [Geometric supplement (15 pp.)](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/geometric-supplement.pdf) · [Combined referee edition (33 pp.)](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/referee.pdf) · [Illustrated intro (5 pp.)](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/two-marked-selmer-v1/why-twelve.pdf) · [All release files](https://github.com/Vector-Mosaic/mathematical-proofs/releases/tag/two-marked-selmer-v1) · [Research page](https://vmosaic.com/research/two-marked-selmer)

| To examine | Start here |
| --- | --- |
| The standalone Mathlib-only Lean statement | [two-marked-selmer/lean/Statement.lean](two-marked-selmer/lean/Statement.lean) and [Solution.lean](two-marked-selmer/lean/Solution.lean) |
| Dual-kernel Lean + Nanoda transcripts (126,849 decls) | [two-marked-selmer/VERIFICATION.md](two-marked-selmer/VERIFICATION.md) and [kernels.txt](two-marked-selmer/verification/kernels.txt) |
| Exact Python polynomial, finite-field, and margin checks | [two-marked-selmer/computations/formal/verify.py](two-marked-selmer/computations/formal/verify.py) |
| Project guide, dependencies, and prior-art comparison | [two-marked-selmer/](two-marked-selmer/) and [DEPENDENCIES.md](two-marked-selmer/DEPENDENCIES.md) |

## Prime quadratic twists of minimal rank in prescribed local square classes

**Version 3 · Proposed proof for independent review · 14 December 2026**

Justin Sublette with ChatGPT Astra 6.3 (Apeiros framework)

For an elliptic curve over the rationals with root number $e$, we propose that a positive proportion of primes $p$ give rank zero for the twist by $ep$, and a positive proportion give rank one for the twist by $-ep$. The two sets of primes may differ. The manuscript treats both analytic and algebraic rank, finiteness of the Tate–Shafarevich group and prescribed local square classes. This would imply both parts of [the signed prime-twist conjecture attributed to Silverman by Kriz and Li](https://arxiv.org/pdf/1710.00294v2#page=1).

**The general Lean proof is conditional.** It assumes elliptic modularity at the exact conductor and a genus-character Gross–Zagier result with a compatible parametrization. The paper invokes published mathematics for those two inputs. Lean proves the arithmetic conclusions for two specific curves without either assumption.

[Read the paper](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists.pdf) · [Proof companion](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-companion.pdf) · [All release files](https://github.com/Vector-Mosaic/mathematical-proofs/releases/tag/prime-quadratic-twists-v3) · [Research page](https://vmosaic.com/research/prime-twists)

| To examine | Start here |
| --- | --- |
| The argument from a composite index to a single prime | [Proposition 6.1, page 11](https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists.pdf#page=11) and [the Lean theorem](prime-quadratic-twists/lean/Proof/Verified.lean#L68-L105) |
| The precise conclusion and assumptions | [Short Lean statement check](prime-quadratic-twists/lean/Check.lean) |
| How to reproduce the checks | [Verification guide](prime-quadratic-twists/VERIFICATION.md) |
| The source, mathematical dependencies and earlier work | [Project guide](prime-quadratic-twists/) and [dependencies](prime-quadratic-twists/DEPENDENCIES.md) |

## Review and corrections

We welcome counterexamples, missing hypotheses, prior references and reproducibility reports. Please [open an issue](https://github.com/Vector-Mosaic/mathematical-proofs/issues) identifying the release and the first step you would challenge. The [contribution guide](CONTRIBUTING.md) explains how to make a report easy to check.

Each release has its own tag. Please cite the version you examined: [two-marked-selmer/CITATION.cff](two-marked-selmer/CITATION.cff) or [prime-quadratic-twists/CITATION.cff](prime-quadratic-twists/CITATION.cff).

## Licensing

For revisions after [9972157a](https://github.com/Vector-Mosaic/mathematical-proofs/commit/9972157a2a021050adacbc800baaa83048adafe6),
Justin Sublette offers original proof code,
manuscripts, documentation and research data under the source-available
[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE) to the extent he holds
the relevant rights. The license covers the protected expression of the
work. It places no restriction on mathematical facts or ideas.

The license excludes Anthropic and the other parties defined in Section 2.
Redistributions and derivatives, including derived datasets and model weights,
must preserve that exclusion. Section 2(c) explains how independent users can
choose their own tools.

The [version 3 release](https://github.com/Vector-Mosaic/mathematical-proofs/releases/tag/prime-quadratic-twists-v3)
retains [Apache 2.0](LICENSE-APACHE-2.0) for its original code and
[CC BY 4.0](LICENSE-CC-BY-4.0) for its original writing. Those grants
continue to apply to that material. The incorporated Lean sources keep
their [upstream licenses and credits](THIRD_PARTY_NOTICES.md).
