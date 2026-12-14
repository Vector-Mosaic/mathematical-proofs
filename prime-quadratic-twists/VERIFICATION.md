# Checking version 3

**The general result is a formally checked implication with two mathematical hypotheses.** The short paper cites published results to supply the inputs. Their match to the exact Lean types remains a question for mathematical review. The two worked examples have unconditional arithmetic conclusions.

## Inspect the hypotheses first

Read the [section parameters](lean/Proof/Verified.lean#L495-L500) as well as the statements below. Lean includes these arguments in the general theorem types.

| Input | What an application must supply |
|---|---|
| [`PrimeModularity`](lean/Proof/ModularData.lean#L21-L24) | For every rational short Weierstrass equation, a normalized newform of weight two and trivial character at the computed conductor. Its coefficient at **every** prime must equal the reduction trace, including at bad primes. Check the [conductor and coefficient comparison](lean/Analytic.md#modularity-at-the-exact-level). |
| [`GrossZagier` and `ClassDerivative`](lean/Proof/ECClassical.lean#L26-L39) | For each curve, **one** [rational parametrization](lean/Proof/ECCharts.lean#L36-L47) at its conductor must work for all allowed embeddings, representative ideals, periods, level data and nontrivial quadratic class characters. The weighted point sum has infinite order exactly when the continued Rankin series has nonzero derivative at 1. Check the [quantifiers and Euler factors](lean/Analytic.md#the-class-derivative-and-its-parametrization). |

The paper's [§11](manuscript/prime-twists.tex#L1440-L1456) explains the comparison with the literature. The longer formal proof derives [split nonvanishing](lean/Moment.md), [the rank bound](lean/Descent.md) and [finiteness](lean/Selmer.md) along its own route.

## Inspect the conclusions

All theorem names in the table belong to `PrimeTwists.Verified`. The [short statement check](lean/Check.lean) spells out the prime counts and equations in library terms.

| Theorem | What to examine |
|---|---|
| [`prescribed_equation`](lean/Proof/Verified.lean#L572-L581) | Theorem 1.1 on the original equation. Check the [local square classes](lean/PrimeTwists/LocalSquare.lean), [root number and outcome](lean/Proof/OnEquation.lean#L19-L36) and [positive density of the witnessing class](lean/PrimeTwists/ClassDensity.lean#L76-L97). |
| [`silverman_simultaneous` and `silverman_counted`](lean/Proof/Verified.lean#L586-L609) | Corollary 1.2 uses the two hypotheses above. One positive constant works for both lower bounds for all sufficiently large cutoffs. Each conclusion includes both ranks and finiteness on the same class. |
| [`exact_prime_transfer`](lean/Proof/Verified.lean#L43-L70) | Remark 6.2 has its own series and modular-form hypotheses. In particular, the allowed indices exclude squares and the theta product has a single character. |
| [`two_classes_finite_from_map`](lean/Proof/Verified.lean#L809-L821) and [`silverman_one_place`](lean/Proof/Verified.lean#L863-L890) | The arithmetic route takes the map and [CM data](lean/Proof/ClassSheet.lean#L25-L33). A [good reduction](lean/Proof/TestSingle.lean#L18-L20) of the genus sum with order divisible by four certifies infinite order. Even order suffices [without rational two-torsion](lean/Proof/TestSingleTorsion.lean#L17-L19). |
| [`congruent_finite`](lean/Proof/Verified.lean#L979-L988) | For $y^2=x^3-p^2x$, rank one on a class inside $p\equiv5\pmod8$ and rank zero on a class inside $p\equiv3\pmod8$, with finiteness on each class. |
| [`eleven_finite`](lean/Proof/Verified.lean#L969-L976) | For $y^2=x^3-432x+8208$, rank one for twists by $p$ on a class with $p\equiv5\pmod8$ and $(p/11)=-1$, and rank zero for twists by $-p$ on a class with $p\equiv3\pmod8$ and $(p/11)=1$. Both classes give finiteness. |

Two conventions matter. `W.quadraticTwistOf 0 (-t)` denotes the twist by $t$. In Lean, `addOrderOf Y = 0` denotes infinite order.

## Reproduce the checks

From this proof directory on Linux, use [Lean 4.36.0](lean/lean-toolchain) and the [pinned packages](lean/lake-manifest.json). The complete build needs substantial memory and disk space. See [setup and resource notes](lean/Checks.md#build-and-print-the-statements) before starting.

```sh
cd lean
sha256sum -c --quiet SHA256SUMS
lake build +Verified:olean
lake env lean Check.lean
lake env lean Proof/Verified.lean
```

The explicit target includes the representation proof and examples. The default Lake target covers a smaller core. Inspect the printed theorem **types** alongside the axiom reports. An implication can use only standard axioms while retaining mathematical hypotheses.

The [recorded checks](lean/Checks.md#recorded-results) cover 113 theorems and three definitions in [the selection](lean/Proof/theorems.txt). Their axiom reports contained only `propext`, `Classical.choice` and `Quot.sound`. Nanoda, an independent checker, accepted the exported proofs and their dependencies. The [export instructions](lean/Checks.md#optional-export-and-independent-kernel-check) separate the declaration inventory from type checking.

## Check the release files and rebuild the paper

Download either ZIP and its matching hash file from the [v3 release](https://github.com/Vector-Mosaic/mathematical-proofs/releases/tag/prime-quadratic-twists-v3). In the download directory run the corresponding command.

```sh
sha256sum -c prime-twists-v3.zip.sha256
sha256sum -c prime-twists-lean-v3.zip.sha256
```

To check the distributed PDFs, use the release's `SHA256SUMS` alongside the downloaded assets. From the proof directory in a working copy, build the two self-contained UTF-8 sources with Tectonic.

```sh
cd manuscript
tectonic --untrusted prime-twists.tex
tectonic --untrusted prime-twists-companion.tex
```

Each source includes its own bibliography or references. Timestamps and typesetting versions can change the bytes of a rebuilt PDF.
