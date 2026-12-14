module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import PrimeTwists.Clopen

@[expose] public section

/-!
# Signed prime twists over the rationals

We use short equations with nonzero discriminant. The rational group, including infinity,
is Mathlib's group of nonsingular points. Its rank is cardinal-valued, so that rank zero
cannot result from truncating an infinite cardinal to a natural number.

The signed implications below are conditional. Their arithmetic input concerns prime
twists in two local prescriptions. The target is the rank assertion of Kriz–Li,
*Prime twists of elliptic curves*, Conjecture 1.1.
-/

namespace PrimeTwists

/-- The equation `y² = x³ + a x + b` over the rationals. -/
@[ext]
structure ShortCurve where
  a : ℚ
  b : ℚ
  disc_ne : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0

namespace ShortCurve

variable (E : ShortCurve)

/-- The corresponding Weierstrass model. -/
def model : WeierstrassCurve ℚ := ⟨0, 0, 0, E.a, E.b⟩

instance : E.model.IsShortNF := ⟨rfl, rfl, rfl⟩

theorem discriminant : E.model.Δ = -16 * (4 * E.a ^ 3 + 27 * E.b ^ 2) :=
  E.model.Δ_of_isShortNF

theorem discriminant_ne_zero : E.model.Δ ≠ 0 := by
  rw [discriminant]
  exact mul_ne_zero (by norm_num) E.disc_ne

instance : E.model.IsElliptic := ⟨isUnit_iff_ne_zero.mpr E.discriminant_ne_zero⟩

theorem nonsingular_iff (x y : ℚ) :
    E.model.toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + E.a * x + E.b := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
    WeierstrassCurve.Affine.equation_iff]
  simp [model, WeierstrassCurve.toAffine]

/-- Every rational elliptic Weierstrass model admits this short presentation. -/
noncomputable def ofWeierstrass (W : WeierstrassCurve ℚ) [W.IsElliptic] : ShortCurve where
  a := (W.toShortNF • W).a₄
  b := (W.toShortNF • W).a₆
  disc_ne := by
    have h := (W.toShortNF • W).isUnit_Δ.ne_zero
    rw [WeierstrassCurve.Δ_of_isShortNF] at h
    exact right_ne_zero_of_mul h

theorem model_ofWeierstrass (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (ofWeierstrass W).model = W.toShortNF • W := by
  apply WeierstrassCurve.ext
  · exact (WeierstrassCurve.a₁_of_isShortNF _).symm
  · exact (WeierstrassCurve.a₂_of_isShortNF _).symm
  · exact (WeierstrassCurve.a₃_of_isShortNF _).symm
  · rfl
  · rfl

/-- The algebraic rank of `E(ℚ)`. -/
noncomputable def rank : Cardinal := Module.rank ℤ E.model.toAffine.Point

open scoped TensorProduct nonZeroDivisors in
/-- The rank agrees with the dimension after rationalization, even with torsion. -/
theorem rank_eq_rational :
    E.rank = Module.rank ℚ (ℚ ⊗[ℤ] E.model.toAffine.Point) := by
  rw [IsFractionRing.rank_right_eq ℤ ℚ]
  exact (IsLocalizedModule.rank_eq ℤ⁰ le_rfl
    (TensorProduct.mk ℤ ℚ E.model.toAffine.Point 1)).symm

/-- Quadratic twist by a nonzero rational parameter. -/
def twist (d : ℚ) (hd : d ≠ 0) : ShortCurve where
  a := d ^ 2 * E.a
  b := d ^ 3 * E.b
  disc_ne := by
    rw [show 4 * (d ^ 2 * E.a) ^ 3 + 27 * (d ^ 3 * E.b) ^ 2 =
      d ^ 6 * (4 * E.a ^ 3 + 27 * E.b ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ hd) E.disc_ne

theorem twist_discriminant (d : ℚ) (hd : d ≠ 0) :
    (E.twist d hd).model.Δ = d ^ 6 * E.model.Δ := by
  rw [discriminant, discriminant]
  dsimp [twist]
  ring

/-- Affine form of the change from `d y² = x³ + a x + b` to the twist's short equation.
The map `(x,y) ↦ (d x,d² y)` is invertible because `d` is nonzero. -/
theorem twist_nonsingular_iff (d : ℚ) (hd : d ≠ 0) (x y : ℚ) :
    (E.twist d hd).model.toAffine.Nonsingular (d * x) (d ^ 2 * y) ↔
      d * y ^ 2 = x ^ 3 + E.a * x + E.b := by
  rw [nonsingular_iff]
  conv_rhs => rw [← mul_right_inj' (pow_ne_zero 3 hd)]
  dsimp [twist]
  ring_nf

/-- Once `d = u²`, the twist is obtained by an admissible change of variables. -/
theorem twist_over_splitting_field (d : ℚ) (hd : d ≠ 0)
    {K : Type*} [Field K] [Algebra ℚ K] (u : Kˣ) (hu : (u : K) ^ 2 = algebraMap ℚ K d) :
    (E.twist d hd).model.baseChange K =
      (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange K) • E.model.baseChange K := by
  rw [WeierstrassCurve.variableChange_def]
  ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, model, twist,
    inv_inv, map_zero, map_mul, map_pow, ← hu] <;> ring

@[simp] theorem twist_one : E.twist 1 one_ne_zero = E := by
  ext <;> simp [twist]

theorem twist_twist (d e : ℚ) (hd : d ≠ 0) (he : e ≠ 0) :
    (E.twist d hd).twist e he = E.twist (d * e) (mul_ne_zero hd he) := by
  ext <;> dsimp [twist] <;> ring

/-- The fixed auxiliary curve twisted by `-1`. -/
def negTwist : ShortCurve := E.twist (-1) (by norm_num)

/-- The twist by a positive prime. -/
def primeTwist (p : ℕ) (hp : p.Prime) : ShortCurve :=
  E.twist p (Nat.cast_ne_zero.mpr hp.ne_zero)

/-- The twist by the negative of a positive prime. -/
def negPrimeTwist (p : ℕ) (hp : p.Prime) : ShortCurve :=
  E.twist (-(p : ℚ)) (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))

theorem negTwist_primeTwist (p : ℕ) (hp : p.Prime) :
    E.negTwist.primeTwist p hp = E.negPrimeTwist p hp := by
  unfold negTwist primeTwist negPrimeTwist
  rw [twist_twist]
  simp

end ShortCurve

/-- The actual rank at a positive prime twist. -/
def RankAt (E : ShortCurve) (j p : ℕ) : Prop :=
  ∃ hp : p.Prime, (E.primeTwist p hp).rank = (j : Cardinal)

/-- The actual rank at a negative prime twist. -/
def NegRankAt (E : ShortCurve) (j p : ℕ) : Prop :=
  ∃ hp : p.Prime, (E.negPrimeTwist p hp).rank = (j : Cardinal)

/-- Minimal ranks for the two applications, with the sign reversed by the second
prescription. The value of `j` is allowed to depend on `E`. -/
def OppositeLocalRanks (E : ShortCurve) : Prop :=
  ∃ j : ℕ, j ≤ 1 ∧ PrimeProportion (RankAt E j) ∧
    PrimeProportion (RankAt E.negTwist (1 - j))

/-- The stronger fixed-sign conclusion. For each of ranks zero and one, the sign
of the twisting parameter is chosen before ranging over the primes. -/
def FixedSignRanks (E : ShortCurve) : Prop :=
  ∀ j : ℕ, j ≤ 1 → PrimeProportion (RankAt E j) ∨ PrimeProportion (NegRankAt E j)

/-- Kriz–Li, Conjecture 1.1. For each alternative the primes are counted once
even when both signs satisfy it. The two proportions need not use the same primes. -/
def SignedSilverman (E : ShortCurve) : Prop :=
  PrimeProportion (fun p => ∃ hp : p.Prime,
    (E.primeTwist p hp).rank = 0 ∨ (E.negPrimeTwist p hp).rank = 0) ∧
  PrimeProportion (fun p => ∃ hp : p.Prime,
    0 < (E.primeTwist p hp).rank ∨ 0 < (E.negPrimeTwist p hp).rank)

/-- Composition of twists identifies the second application's prime family
with the actual twists by negative primes. -/
theorem fixed_sign_of_opposite (E : ShortCurve) (h : OppositeLocalRanks E) :
    FixedSignRanks E := by
  obtain ⟨i, hi, hpos, hneg⟩ := h
  intro j hj
  by_cases hji : j = i
  · exact .inl (hji.symm ▸ hpos)
  · have heq : 1 - i = j := by omega
    rw [heq] at hneg
    right
    refine hneg.mono ?_
    rintro p _ ⟨hp, hr⟩
    exact ⟨hp, by rwa [← E.negTwist_primeTwist]⟩

theorem signed_of_fixed_sign (E : ShortCurve) (h : FixedSignRanks E) :
    SignedSilverman E := by
  constructor
  · rcases h 0 (by decide) with hpos | hneg
    · refine hpos.mono ?_
      rintro p _ ⟨hp, hr⟩
      exact ⟨hp, .inl (by simpa using hr)⟩
    · refine hneg.mono ?_
      rintro p _ ⟨hp, hr⟩
      exact ⟨hp, .inr (by simpa using hr)⟩
  · rcases h 1 le_rfl with hpos | hneg
    · refine hpos.mono ?_
      rintro p _ ⟨hp, hr⟩
      exact ⟨hp, .inl (by simp [hr])⟩
    · refine hneg.mono ?_
      rintro p _ ⟨hp, hr⟩
      exact ⟨hp, .inr (by simp [hr])⟩

theorem signed_of_opposite (E : ShortCurve) (h : OppositeLocalRanks E) :
    SignedSilverman E :=
  signed_of_fixed_sign E (fixed_sign_of_opposite E h)

/-- Any rational elliptic Weierstrass model may be used as input. -/
theorem signed_for_all_models (h : ∀ E : ShortCurve, OppositeLocalRanks E)
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedSilverman (ShortCurve.ofWeierstrass W) :=
  signed_of_opposite _ (h _)

/-! ## The two local prescriptions

We keep the root-number formula as an explicit hypothesis. Its argument is an
arbitrary signed squarefree integer congruent to 1 modulo 8 and coprime to the
conductor. In this case the dyadic Kronecker factor is 1, so Mathlib's Jacobi
symbol also gives the correct value for even conductors.
-/

/-- Matching a residue modulo eight and all the Legendre symbols at primes in `S`.
The test at two, if present, is redundant. We apply this to `a = 1` and `a = -1`. -/
def localClass (S : Finset ℕ) (a d : ℤ) : Prop :=
  d ≡ a [ZMOD 8] ∧ ∀ q ∈ S, ∀ hq : q.Prime,
    @legendreSym q ⟨hq⟩ d = @legendreSym q ⟨hq⟩ a

theorem localClass.neg_one {S : Finset ℕ} {d : ℤ} (h : localClass S (-1) d) :
    localClass S 1 (-d) := by
  refine ⟨by simpa only [neg_neg] using h.1.neg, ?_⟩
  intro q hq hp
  let _ : Fact q.Prime := ⟨hp⟩
  rw [← neg_one_mul d, legendreSym.mul, h.2 q hq hp, ← sq, legendreSym.at_one]
  exact legendreSym.sq_one q (by simp)

/-- The conductor can have arbitrary prime power divisors. Each factor in the
Jacobi product is one, including repeated factors in the prime factorization. -/
theorem localClass.jacobi_one {S : Finset ℕ} {N : ℕ} {d : ℤ}
    (h : localClass S 1 d) (hS : N.primeFactors ⊆ S) : jacobiSym d N = 1 := by
  unfold jacobiSym
  apply List.prod_eq_one
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_pmap.mp hx
  have hp := Nat.prime_of_mem_primeFactorsList hq
  exact (h.2 q (hS (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)) hp).trans
    (@legendreSym.at_one q ⟨hp⟩)

/-- The coprime twist formula restricted to the discriminants needed here. -/
def RootTwistRule (E : ShortCurve) (N : ℕ) (w : ShortCurve → ℤˣ) : Prop :=
  ∀ (d : ℤ) (hd : (d : ℚ) ≠ 0), Squarefree d → d ≡ 1 [ZMOD 8] → d.gcd N = 1 →
    (w (E.twist d hd) : ℤ) = (w E : ℤ) * d.sign * jacobiSym d N

theorem RootTwistRule.on_squares {E : ShortCurve} {N : ℕ} [NeZero N] {w : ShortCurve → ℤˣ}
    {S : Finset ℕ} (rule : RootTwistRule E N w) (hS : N.primeFactors ⊆ S)
    (d : ℤ) (hd : (d : ℚ) ≠ 0) (hsq : Squarefree d) (h : localClass S 1 d) :
    (w (E.twist d hd) : ℤ) = (w E : ℤ) * d.sign := by
  have hJ := h.jacobi_one hS
  have hgcd : d.gcd N = 1 := by
    by_contra hbad
    exact one_ne_zero (hJ.symm.trans (jacobiSym.eq_zero_iff_not_coprime.mpr hbad))
  rw [rule d hd hsq h.1 hgcd, hJ, mul_one]

theorem RootTwistRule.positive {E : ShortCurve} {N : ℕ} [NeZero N] {w : ShortCurve → ℤˣ}
    {S : Finset ℕ} (rule : RootTwistRule E N w) (hS : N.primeFactors ⊆ S)
    (p : ℕ) (hp : p.Prime) (h : localClass S 1 p) :
    (w (E.primeTwist p hp) : ℤ) = (w E : ℤ) := by
  have hprime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hd : ((p : ℤ) : ℚ) ≠ 0 := by simpa using hp.ne_zero
  simpa only [Int.cast_natCast, Int.sign_natCast_of_ne_zero hp.ne_zero, mul_one,
    ShortCurve.primeTwist] using rule.on_squares hS p hd hprime.squarefree h

theorem RootTwistRule.negative {E : ShortCurve} {N : ℕ} [NeZero N] {w : ShortCurve → ℤˣ}
    {S : Finset ℕ} (rule : RootTwistRule E N w) (hS : N.primeFactors ⊆ S)
    (p : ℕ) (hp : p.Prime) (h : localClass S (-1) p) :
    (w (E.negTwist.primeTwist p hp) : ℤ) = -(w E : ℤ) := by
  have hprime : Prime (-(p : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have hd : ((-(p : ℤ)) : ℚ) ≠ 0 := by simpa using hp.ne_zero
  rw [E.negTwist_primeTwist]
  simpa only [Int.cast_neg, Int.cast_natCast, Int.sign_neg, Int.sign_natCast_of_ne_zero hp.ne_zero,
    mul_neg, mul_one, ShortCurve.negPrimeTwist] using
    rule.on_squares hS (-(p : ℤ)) hd hprime.squarefree h.neg_one

/-- Least nonnegative rank of even or odd parity for a given root number. -/
def minimumRank (w : ℤ) : ℕ := if w = 1 then 0 else 1

/-- Arithmetic conclusion restricted to a prescription. This hypothesis makes
no claim about primes in the opposite prescription. -/
def LocalMinimalRank (E : ShortCurve) (S : Finset ℕ) (a : ℤ) (w : ShortCurve → ℤˣ) : Prop :=
  PrimeProportion fun p => localClass S a p ∧ ∃ hp : p.Prime,
    (E.primeTwist p hp).rank = (minimumRank (w (E.primeTwist p hp) : ℤ) : Cardinal)

/-- The sign reversal follows from the coprime twist law for the original curve.
No comparison of the conductors of the two curves is needed here. -/
theorem opposite_of_local (E : ShortCurve) {N : ℕ} [NeZero N]
    {S : Finset ℕ} {w : ShortCurve → ℤˣ} (rule : RootTwistRule E N w)
    (hS : N.primeFactors ⊆ S) (hpos : LocalMinimalRank E S 1 w)
    (hneg : LocalMinimalRank E.negTwist S (-1) w) : OppositeLocalRanks E := by
  refine ⟨minimumRank (w E : ℤ), by unfold minimumRank; split <;> decide, ?_, ?_⟩
  · refine PrimeProportion.mono hpos ?_
    rintro p _ ⟨h, hp, hr⟩
    rw [rule.positive hS p hp h] at hr
    exact ⟨hp, hr⟩
  · have hflip : minimumRank (-(w E : ℤ)) = 1 - minimumRank (w E : ℤ) := by
      rcases Int.units_eq_one_or (w E) with hw | hw <;> norm_num [hw, minimumRank]
    refine PrimeProportion.mono hneg ?_
    rintro p _ ⟨h, hp, hr⟩
    rw [rule.negative hS p hp h, hflip] at hr
    exact ⟨hp, hr⟩

#print axioms ShortCurve.rank_eq_rational
#print axioms ShortCurve.model_ofWeierstrass
#print axioms ShortCurve.nonsingular_iff
#print axioms ShortCurve.twist_discriminant
#print axioms ShortCurve.twist_nonsingular_iff
#print axioms ShortCurve.twist_over_splitting_field
#print axioms ShortCurve.twist_twist
#print axioms ShortCurve.negTwist_primeTwist
#print axioms opposite_of_local
#print axioms fixed_sign_of_opposite
#print axioms signed_of_opposite
#print axioms signed_for_all_models

end PrimeTwists
