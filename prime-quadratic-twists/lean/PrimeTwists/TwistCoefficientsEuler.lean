module

public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

@[expose] public section

/-!
# Quadratic characters and formal Euler products

Multiplying the nth coefficient by the Kronecker symbol is a homomorphism for
Dirichlet convolution. For a local polynomial this amounts to rescaling its variable.
The Euler products here converge coefficientwise, with no analytic hypothesis.
-/

noncomputable section

namespace PrimeTwists.TwistCoefficients

open TauCeti ArithmeticFunction Filter

def weighted (d : ℤ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => kroneckerSym d n * f n, by simp⟩

/-- Coefficientwise multiplication by a quadratic character respects convolution. -/
def weight (d : ℤ) : ArithmeticFunction ℤ →* ArithmeticFunction ℤ where
  toFun := weighted d
  map_one' := by
    ext n
    change kroneckerSym d n * (1 : ArithmeticFunction ℤ) n = _
    by_cases h : n = 1 <;> simp [h]
  map_mul' f g := by
    ext n
    change kroneckerSym d n * (f * g) n = _
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hm : x.1 * x.2 ≠ 0 := he ▸ hn
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hm
    change kroneckerSym d n * (f x.1 * g x.2) =
      kroneckerSym d x.1 * f x.1 * (kroneckerSym d x.2 * g x.2)
    rw [← he, Nat.cast_mul, kroneckerSym_mul_right d (by exact_mod_cast h₁)
      (by exact_mod_cast h₂)]
    ring

theorem weight_apply (d : ℤ) (f : ArithmeticFunction ℤ) (n : ℕ) :
    weight d f n = kroneckerSym d n * f n := rfl

theorem weight_ofPowerSeries (d : ℤ) {q : ℕ} (hq : 1 < q) (f : PowerSeries ℤ) :
    weight d (ofPowerSeries q f) = ofPowerSeries q (PowerSeries.rescale (kroneckerSym d q) f) := by
  ext n
  rw [weight_apply]
  by_cases hn : ∃ k : ℕ, q ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    rw [ofPowerSeries_apply_pow hq, ofPowerSeries_apply_pow hq, PowerSeries.coeff_rescale,
      Nat.cast_pow, kroneckerSym_pow_right]
  rw [ofPowerSeries_apply hq, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn,
    Function.extend_apply' _ _ _ hn, Pi.zero_apply, mul_zero]

theorem weight_eulerProduct {ι : Type*} (d : ℤ) (q : ι → ℕ) [Northcott q] (hq : ∀ i, 1 < q i)
    (f g : ι → PowerSeries ℤ) (hf : ∀ i, (f i).constantCoeff = 1)
    (hg : ∀ i, (g i).constantCoeff = 1)
    (h : ∀ i, g i = PowerSeries.rescale (kroneckerSym d (q i)) (f i)) (n : ℕ) :
    eulerProduct (fun i => ofPowerSeries (q i) (g i)) n =
      kroneckerSym d n * eulerProduct (fun i => ofPowerSeries (q i) (f i)) n := by
  obtain ⟨s, hs, ht⟩ := ((tendsTo_eulerProduct_ofPowerSeries q f hf n).and
    (tendsTo_eulerProduct_ofPowerSeries q g hg n)).exists
  rw [← hs, ← ht, ← weight_apply, map_prod]
  simp_rw [weight_ofPowerSeries d (hq _), h]

section LocalField

open WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem constantCoeff_localPolynomial (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPolynomial R : PowerSeries ℤ) = 1 := by
  classical
  unfold localPolynomial
  split_ifs <;> simp

/-- The rescaling identity for local polynomials passes to their reciprocal series. -/
theorem series_of_polynomial (W W' : WeierstrassCurve K) (a : ℤ)
    (h : (W'.localPolynomial R : PowerSeries ℤ) = PowerSeries.rescale a (W.localPolynomial R)) :
    W'.localPowerSeries R = PowerSeries.rescale a (W.localPowerSeries R) := by
  unfold localPowerSeries
  apply left_inv_eq_right_inv
    (PowerSeries.invOfUnit_mul (W'.localPolynomial R : PowerSeries ℤ) 1 (constantCoeff_localPolynomial R W'))
  rw [h, ← map_mul,
    PowerSeries.mul_invOfUnit _ _ (constantCoeff_localPolynomial R W), map_one]

end LocalField

#print axioms weight
#print axioms weight_ofPowerSeries
#print axioms weight_eulerProduct
#print axioms series_of_polynomial

end PrimeTwists.TwistCoefficients

end
