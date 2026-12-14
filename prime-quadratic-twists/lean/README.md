# Prime quadratic twists of minimal rank

Justin Sublette with ChatGPT Astra 6.3 (Apeiros framework) · Version 3 · 14 December 2026

This project formalizes a proposed solution of the signed prime-twist problem for elliptic curves over the rationals. Start with [the full theorem statements](Proof/Verified.lean). There are three different claims.

* **For every rational elliptic curve** the deduction uses two explicit hypotheses. They are elliptic modularity and a genus-character Gross–Zagier theorem including existence of a suitable map. Their classical realizations need mathematical review. This is a conditional Lean proof of the general theorem.
* **Given a map and one suitable genus sum** the arithmetic proof uses neither of these hypotheses. One finite reduction can certify infinite order. The output consists of two positive-density classes of primes with ranks zero and one respectively and finite Tate–Shafarevich groups.
* **For two particular curves** the project constructs its own data. Lean proves the arithmetic conclusions with no remaining mathematical hypotheses on these examples. The level-32 and level-11 examples exercise different rational two-torsion cases.

## Build and inspect

Run the following from the project root with Lean 4.36.0 and the pinned dependencies. See [Checks.md](Checks.md) for setup, memory, verification and the difference between the full target and the smaller core.

```sh
lake build +Verified:olean
lake env lean Check.lean
lake env lean Proof/Verified.lean
```

The second command checks a [short restatement](Check.lean) with all three conclusions expressed in the underlying library's terms. The last command displays the theorem types and the axiom reports. Read the types, including parameters inherited from section variables. A printed list of only standard axioms is consistent with a theorem of the form `A → B → C`, even when the existence assertions in `A` and `B` remain open in the formalization.

## The general deduction

All the short names below are in `PrimeTwists.Verified`.

| Result | What the conclusion says |
|---|---|
| `prescribed_equation` | Theorem 1.1 for any rational Weierstrass equation. The functional equation and both ranks use the original curve's twist. Each prime in the class satisfies the local conditions and the Tate–Shafarevich group of its twist is finite. |
| `silverman_simultaneous` | Corollary 1.2. Let $e$ be the original root number. One class gives both ranks zero for $ep$. Another gives both ranks one for $-ep$. Both include finiteness on the very same class as the two rank conclusions. |
| `silverman_counted` | The same two signs and one $c>0$ give at least $c\pi(X)$ primes for each conclusion for all sufficiently large $X$. |
| `silverman` | One constant $c>0$ gives both lower bounds at every sufficiently large cutoff. At least $c\pi(X)$ primes allow rank zero for one sign, and at least $c\pi(X)$ allow positive rank for one sign. This is [Kriz–Li, Conjecture 1.1](https://arxiv.org/pdf/1710.00294v2#page=1). |
| `silverman_finite` | For an arbitrary rational Weierstrass equation defining an elliptic curve, choose a single $e\in\{1,-1\}$. The twists by $ep$ have rank zero on one Chebotarev class and the twists by $-ep$ have rank one on another. Both assertions include finiteness of the full Tate–Shafarevich group. |
| `ranks_from_periods` and `prescribed_from_periods` | On a short rational model, prescribe local units at any finite set containing 2 and all primes of the conductor. The root number is constant for positive squarefree parameters in those square classes. On one Chebotarev class the analytic order and the rational rank are both $(1-w)/2$ and the Tate–Shafarevich group is finite. |
| `fixed_sign_from_periods` | Apply the prescription argument to get both ranks with analytic order on the short model of a general equation. |

**Sign convention.** For the quadratic twist by $t$ in the paper the library uses `W.quadraticTwistOf 0 (-t)`. The negation in the first twist of `silverman_simultaneous` therefore denotes a twist by $ep$. A prime in one of the classes need not belong to the other class.

[OnEquation.lean](Proof/OnEquation.lean) states `Root` and `Outcome` directly in terms of the algorithmic conductor, continuation of the full Dirichlet series, its order of vanishing, the rank of the rational point group and the full Tate–Shafarevich group. The coordinate change preserves the series at the bad primes too. The theorem `silverman_finite` provides a second arithmetic derivation via a finite witness.

[LocalSquare.lean](PrimeTwists/LocalSquare.lean) connects the local units to congruences. [Height.lean](PrimeTwists/Height.lean) defines `Ranks` using continuation of the elliptic series, its order at 1, the rank of the group of rational points and the actual Tate–Shafarevich group. [Silverman.lean](PrimeTwists/Silverman.lean) spells out the signed conclusion. [PrimeProportion](PrimeTwists/Clopen.lean) gives a fixed positive lower bound for the proportion at every sufficiently large cutoff. [ChebotarevClass](PrimeTwists/Class.lean) permits finitely many omissions. Its [density theorem](PrimeTwists/ClassDensity.lean) gives a positive natural density relative to the primes for the witnessing class. The full set of successful primes could be larger.

## What remains external

1. [PrimeModularity](Proof/ModularData.lean) asks for a normalized, weight-two newform at the algorithmic conductor, of trivial character, realizing the prime coefficients including the bad primes. The project recovers the [other coefficients](Proof/PrimeCoefficients.lean) by recurrence. Identifying the algorithmic conductor with the arithmetic conductor in the cited modularity theorem is part of the external application.
2. [Elliptic.Specialize.GrossZagier](Proof/ECClassical.lean) asks for one rational parametrization per curve at its conductor. For the allowed complex period and class-character data, the weighted sum has infinite order if and only if the continued Rankin series has nonzero central derivative. Read `ClassDerivative` and the [parameter charts](Proof/ECCharts.lean) for the quantifiers. The same map must work throughout.

[The comparison with the literature](Analytic.md) gives the normalizations and scope. The project also contains earlier, modular implications such as `prescribed_prime_twists` with additional hypotheses. Use the results in the table for the general deduction. The stronger [proof](Proof/FCRanks.lean) constructs the required geometric data for the chosen map, proves the split-twist nonvanishing input, and passes from the nonzero point to ranks and finiteness by descent.

## From one genus sum

| Result | Data or specialization |
|---|---|
| `two_classes_finite_from_map` | A [rational map at the conductor](Proof/ECCharts.lean), a [sheet](Proof/ClassSheet.lean) and a genus sum of infinite order. Each of the two factors can be replaced by a prime of the same sign and prescribed unit square classes, preserving rank and giving finiteness. |
| `one_place` and `one_place_even` | Infinite order is equivalent to a reduction with order divisible by four. Even order suffices when the curve has no rational point of order two. Here `addOrderOf Y = 0` means infinite order. The identity has order one. |
| `silverman_one_place` | For a given curve, the map, sheet and one of these finite tests give the exact signed arithmetic conclusion. This theorem does not construct such data for an arbitrary curve. |
| `congruent_finite` | For $y^2=x^3-p^2x$, rank one on a class inside $5\bmod 8$ and rank zero on a class inside $3\bmod 8$, with finiteness in both classes. A separate descent treats rank zero for the entire latter progression. |
| `eleven_finite` | For $y^2=x^3-432x+8208$, rank one for $+p$ on a class with $p\equiv5\bmod8$ and $(p/11)=-1$, rank zero for $-p$ on a class with $p\equiv3\bmod8$ and $(p/11)=1$, and finiteness on both classes. |

The formulas for the examples are in the last part of [Verified.lean](Proof/Verified.lean). The level-eleven example uses the explicit marked map and the prime 103. `eleven_from_map` is a different implication with an additional premise.

## How the proof is organized

These fifteen chapters are also available as a companion PDF in the complete paper package.

* [Classical inputs](Analytic.md) and [split twists](Moment.md) explain the Rankin identity and double Dirichlet series.
* [Reduction](Reduction.md), [periods](Periods.md) and [geometry](Geometry.md) identify the complex points and verify the lifting correspondence. See [period attribution](Proof/TAUCETI.md) for adapted material.
* [Division](Division.md), [orbits](Orbits.md), [weight-two representations](Deligne.md) and [prime transfer](Transfer.md) pass from the seed to prime indices. The representation input uses a [ported proof](Representation/PORTING.md).
* [Hecke relations](Hecke.md), [first descent](FirstDescent.md) and [two-prime descent](Descent.md) prove the rank sum.
* [Control of restriction](Scalar.md) and [finiteness](Selmer.md) bound the orders of locally trivial classes. [Fricke reflection](Reflection.md) identifies the rank-one factor by its sign.

## One geometric seed

`prime_points_from_seed` in [Verified](Proof/Verified.lean) isolates the step from one point to many. Fix a positive level $n$, a positive modulus $M$ divisible by 8 and the primes of $n$, a sign $\varepsilon$, and a [Heegner pair](PrimeTwists/CMInput.lean) $(\delta,\varepsilon m_0)$ with $m_0$ prime to $M$. Suppose a [class point](PrimeTwists/ClassPoint.lean) in the chosen collection $C$ has infinite order at this pair. Assume that outside finitely many primes the chosen seed has the reduction models and [unordered lifts](PrimeTwists/Lifting.lean) specified by `HasLifting`. This condition includes the other discriminants in the lifting correspondence. It does not assume that any further point has infinite order.

Lean produces a Chebotarev class of primes $r$ in the square classes of $m_0$ at the primes of $M$. For each such prime there is a point of infinite order in $C$ for $(\delta,\varepsilon r)$. This uses the geometry in the reduction hypothesis only for the given seed. It requires no modularity assumption on the elliptic curve, split nonvanishing, height formula or low-rank theorem. The [proof](Proof/SeedTransfer.lean) chooses an inert prime after fixing the precision bound, preserves the original seed at one orientation, then applies [Geometry.prime_points](PrimeTwists/Geometry.lean) using the proved weight-two theorem.

## An exact transfer theorem

[`exact_prime_transfer`](Proof/Verified.lean) proves the compactness variant in Remark 6.2. For a convergent series whose product with the scaled unary theta function belongs to one weight-two character space, a nonzero allowed coefficient suffices. One Chebotarev class of primes in the prescription attains the largest two-adic absolute value at the fixed multiples of all allowed indices. The original coefficients need no algebraicity or integrality hypothesis. The imported representation theorem is [specialized to the given embedding](Proof/Specialize.lean). The result `prime_transfer_at_place` realizes any specified valuation above 2 on a number field. Both results are independent of elliptic modularity and the genus-character height formula. See [the proof](Transfer.md#exact-attainment-by-compactness), [the extremal trace](PrimeTwists/Maximum.lean) and [the triangular estimate](PrimeTwists/ThetaMaximum.lean).
