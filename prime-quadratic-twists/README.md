# Prime quadratic twists of minimal rank in prescribed local square classes

Justin Sublette with ChatGPT Astra 6.3 (Apeiros framework)

Version 3 · 14 December 2026 · Proposed proof for independent review

**The general Lean result is conditional.** It proves the deduction from [elliptic modularity](lean/Proof/ModularData.lean#L21-L24) and a [genus-character Gross–Zagier statement](lean/Proof/ECClassical.lean#L26-L39) that includes the existence of a suitable map. The paper gives a mathematical argument for applying the published theorems. Whether they supply precisely those hypotheses is a central question for review.

A separate arithmetic proof starts with a map and one suitable genus sum. **For the curves of conductors 32 and 11, Lean constructs the data and proves the arithmetic conclusions unconditionally.** Those conclusions give rational ranks and finiteness of the Tate–Shafarevich group on specified classes of primes.

[Paper PDF][paper] · [Companion PDF][companion] · [Lean statements](lean/Proof/Verified.lean) · [Verification](VERIFICATION.md) · [Sources and credits](DEPENDENCIES.md) · [Project page](https://vmosaic.com/research/prime-twists)

## The prime-twist question

Fix an elliptic curve $E$ over the rationals. For a positive prime $p$, we may twist its equation by $p$ or by $-p$. Does a positive proportion of primes allow a twist of rank zero? Does a positive proportion allow one of positive rank? These are the two parts of the conjecture attributed to Silverman in [Kriz and Li, Conjecture 1.1](https://arxiv.org/pdf/1710.00294v2#page=1).

[Theorem 1.1](manuscript/prime-twists.tex#L71-L82) proposes a stronger local result. Choose an odd residue modulo 8 and a Legendre symbol at each odd prime of bad reduction. One may also prescribe a Legendre symbol at any finite list of other odd primes. These choices describe unit square classes. Among positive squarefree parameters satisfying them, the twist has constant root number $w$.

The proposed result produces a **positive-density Chebotarev class** of primes $p$ meeting the prescription. Every twist in this class has finite Tate–Shafarevich group and satisfies

$$
\operatorname{ord}_{s=1}L(E^{(p)},s)
= \operatorname{rank} E^{(p)}(\mathbb Q)
= \frac{1-w}{2}.
$$

Here a class consists of the unramified primes whose Frobenius belongs to one conjugacy class in a fixed finite Galois extension, allowing finitely many omissions. Density is relative to the primes.

[Corollary 1.2](manuscript/prime-twists.tex#L84-L95) applies the theorem twice. Taking $p$ locally square preserves the original root number $e=w(E)$. Starting from the twist by $-1$ and taking $-p$ locally square gives the opposite root number. In particular, the twist by $ep$ has rank zero on one class and the twist by $-ep$ has rank one on another. **The two prime sets can differ.** The result gives no percentage uniform in $E$, no density formula for the full set of successful primes and no proof of the general Birch and Swinnerton-Dyer conjecture.

## How to review the proof

1. **Read the short proof.** [Paper][paper], §§1–7, pp. 1–14. Pair two twists of opposite root numbers. A genus-character sum detects when the variable twist has minimal rank. Encode its reduction in a theta series, then use a trace identity to move from an allowed index to a prime while retaining the local square classes.
2. **Compare the mathematics with Lean.** Start at [§11](manuscript/prime-twists.tex#L1440-L1456), [companion chapter A](lean/Analytic.md) and [the short statement check](lean/Check.lean). The [verification guide](VERIFICATION.md) connects the theorem names, assumptions and examples to their definitions. The longer Lean route proves several steps for which the short paper cites classical results.
3. **Reproduce the examples.** In this directory run the [exact arithmetic script](computations/check_examples.py) using Python 3.10 or later and its standard library.

```sh
python3 computations/check_examples.py
```

The script starts with the equations in §§9–10. At level 32 it checks that all four ordered pairs give $x(P-Q)=5/4$ by arithmetic in a biquadratic field. At level 11 it checks all five cycles among 115 initial markings modulo 103. Each reduced genus sum has order six. The proofs relating those finite calculations to ranks for infinitely many primes are in the paper and Lean sources.

### Where a missing hypothesis would matter

| Location | Question to check |
|---|---|
| [§2](manuscript/prime-twists.tex#L106-L181) | Does the preliminary twist give the required unit classes, including at 2? Does the genus-character product recover the primitive derivative for either assignment of the two signs? |
| [§3](manuscript/prime-twists.tex#L182-L229) | Can the Kummer argument detect arbitrarily large 2-primary order at an inert prime, including for curves with complex multiplication and intersecting division fields? |
| [§4](manuscript/prime-twists.tex#L230-L318) | Does fixing the tangent and level actions give one orbit per ideal class? Check the extra bit at 2, the Weil-pairing sign and exceptional automorphisms. |
| [§5](manuscript/prime-twists.tex#L319-L404) | Does the bound on torsion survive clearing orbit sizes and inverting characters? Does theta multiplication give one character with the required level support? |
| [Proposition 6.1](manuscript/prime-twists.tex#L405-L495) | Can the fixed Fourier index share primes with the level? Check oldforms, Eisenstein terms, repeated prime powers and the common determinant that lets the trace reduction preserve every quadratic signature. |
| [Remark 6.2 and §7](manuscript/prime-twists.tex#L496-L509) | Does the maximal trace norm control every allowed coefficient, including strides with extra prime factors? Is the strict inequality retained at primes when only squarefree indices have a geometric interpretation? |
| [§§8–10](manuscript/prime-twists.tex#L510-L1439) | Do the two computations use the stated map on cyclic subgroups? Does reduction at 103 preserve the marking and signs? |
| [Companion chapters K–N](lean/README.md#how-the-proof-is-organized) | Are the descent constants independent of the Selmer class and auxiliary primes? How does the proof handle all prime powers, including powers of two? |

A useful objection identifies the earliest failing step, gives its location and explains which condition is missing. A concrete test case is especially useful. References to prior proofs, equivalent results and shorter deductions are welcome. We make no claim of priority.

## Reading the companion

| Chapters | Subject | Source chapters with links into Lean |
|---|---|---|
| [A–B][ab] | The two hypotheses and the split twist | [Classical inputs](lean/Analytic.md) · [Nonvanishing](lean/Moment.md) |
| [C–E][ce] | The same CM points in the derivative and reduction calculations | [Reduction](lean/Reduction.md) · [Periods](lean/Periods.md) · [Geometry](lean/Geometry.md) |
| [F–I][fi] | Detecting a point and reaching a prime index | [Division](lean/Division.md) · [Orbits](lean/Orbits.md) · [Representations](lean/Deligne.md) · [Transfer](lean/Transfer.md) |
| [J–L][jl] | Hecke relations and the two rank bounds | [Hecke](lean/Hecke.md) · [First descent](lean/FirstDescent.md) · [Two-prime descent](lean/Descent.md) |
| [M–O][mo] | Restriction, finiteness and which factor has rank one | [Scalars](lean/Scalar.md) · [Selmer groups](lean/Selmer.md) · [Reflection](lean/Reflection.md) |

## Version 3 downloads and sources

| Material | Download | Source in this directory |
|---|---|---|
| Research preprint | [Paper PDF][paper] | [LaTeX](manuscript/prime-twists.tex) |
| Guide to the Lean proof | [Companion PDF][companion] | [LaTeX](manuscript/prime-twists-companion.tex) |
| Complete package | [ZIP][full] · [SHA-256][fullhash] | [Citation](CITATION.cff) · [Build and check](VERIFICATION.md) |
| Lean project | [ZIP][lean] · [SHA-256][leanhash] | [Source guide](lean/README.md) · [Checks](lean/Checks.md) |

See the [tagged release][release] and its [checksums][sums]. The [dependencies and credits](DEPENDENCIES.md) identify earlier mathematical work, imported proofs and license notices.

[paper]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists.pdf
[companion]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-companion.pdf
[ab]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-companion.pdf#page=3
[ce]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-companion.pdf#page=22
[fi]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-companion.pdf#page=40
[jl]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-companion.pdf#page=58
[mo]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-companion.pdf#page=82
[full]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-v3.zip
[fullhash]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-v3.zip.sha256
[lean]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-lean-v3.zip
[leanhash]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/prime-twists-lean-v3.zip.sha256
[sums]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/download/prime-quadratic-twists-v3/SHA256SUMS
[release]: https://github.com/Vector-Mosaic/mathematical-proofs/releases/tag/prime-quadratic-twists-v3
