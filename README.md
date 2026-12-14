# Mathematical proofs

Research papers, Lean formalizations and reproducible calculations from [Vector Mosaic](https://vmosaic.com). Each project documents the mathematical statement, what its formal proof establishes, and the assumptions that remain outside the formalization.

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

Each release has its own tag. Please cite the version you examined. [Citation for the prime-twist preprint](prime-quadratic-twists/CITATION.cff).

## Licensing

Original proof code and verification programs are available under [Apache 2.0](LICENSE). Original manuscripts, accompanying prose and documentation are available under [CC BY 4.0](LICENSE-CC-BY-4.0). Incorporated work retains its original notices and terms. See [third-party credits](THIRD_PARTY_NOTICES.md) for the upstream projects, source changes and licenses.
