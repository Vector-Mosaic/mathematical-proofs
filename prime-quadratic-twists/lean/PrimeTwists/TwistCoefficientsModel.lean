module

public import PrimeTwists.TwistCoefficientsTrace
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic

@[expose] public section

/-!
# Minimal models under twisting by an odd fundamental discriminant

The integral twist with parameters `(1,n)` has discriminant multiplier `(1 - 4n)^6`.
For a unit parameter the original and twisted minimal equations correspond by applying
the construction twice. At a prime dividing the squarefree parameter, a good model
acquires discriminant valuation six, so its twist is still minimal.
-/

noncomputable section

namespace PrimeTwists.TwistCoefficients

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- Twisting carries isomorphic equations to isomorphic equations. -/
theorem twist_change {A : Type*} [CommRing A] (W : WeierstrassCurve A)
    (C : VariableChange A) (n : A) :
    ∃ D : VariableChange A, D • W.quadraticTwistOf 1 n = (C • W).quadraticTwistOf 1 n := by
  refine ⟨⟨C.u, (1 - 4 * n) * C.r, C.s, (1 - 4 * n) * C.t⟩, ?_⟩
  ext <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
      a₄_quadraticTwistOf, a₆_quadraticTwistOf] <;> ring

theorem twist_parameter (A : Type*) [CommRing A] {d n : ℤ} (he : d = 1 - 4 * n) :
    (1 : A) ^ 2 - 4 * (n : A) = (d : A) := by
  rw [he, one_pow]
  push_cast
  rfl

section Local

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]

private theorem twist_baseChange (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W]
    (n : ℤ) :
    ((integralModel R W).quadraticTwistOf 1 n).baseChange K = W.quadraticTwistOf 1 n := by
  rw [baseChange_quadraticTwistOf, baseChange_integralModel_eq, map_one, map_intCast]

theorem twist_integral (W : WeierstrassCurve K) [WeierstrassCurve.IsIntegral R W] (n : ℤ) :
    WeierstrassCurve.IsIntegral R (W.quadraticTwistOf 1 n) :=
  ⟨⟨_, (twist_baseChange R W n).symm⟩⟩

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

theorem twist_reduction (W : WeierstrassCurve K) [IsMinimal R W] (n : ℤ)
    [IsMinimal R (W.quadraticTwistOf 1 n)] :
    (W.quadraticTwistOf 1 n).reduction R = (W.reduction R).quadraticTwistOf 1 n := by
  rw [reduction, reduction, integralModel_eq_of_baseChange_eq (twist_baseChange R W n),
    map_quadraticTwistOf, map_one, map_intCast]

theorem twist_valuation (W : WeierstrassCurve K) {d n : ℤ} (he : d = 1 - 4 * n) :
    valuation K (maximalIdeal R) (W.quadraticTwistOf 1 n).Δ =
      valuation K (maximalIdeal R) (d : K) ^ 6 * valuation K (maximalIdeal R) W.Δ := by
  rw [Δ_quadraticTwistOf, twist_parameter K he, map_mul, map_pow]

/-- A unit twist of a minimal model is minimal, including at bad reduction. -/
theorem minimal_twist_unit (W : WeierstrassCurve K) [IsMinimal R W] {d n : ℤ}
    (he : d = 1 - 4 * n) (hu : valuation K (maximalIdeal R) (d : K) = 1) :
    IsMinimal R (W.quadraticTwistOf 1 n) := by
  have hu' : IsUnit ((1 : K) ^ 2 - 4 * (n : K)) := by
    rw [twist_parameter K he, isUnit_iff_ne_zero]
    exact fun h => zero_ne_one (by rwa [h, map_zero] at hu)
  let T := W.quadraticTwistOf 1 n
  have : WeierstrassCurve.IsIntegral R T := twist_integral R W n
  obtain ⟨C, hC⟩ := T.exists_smul_eq_minimal R
  have hC' : C⁻¹ • T.minimal R = T := by rw [← hC, inv_smul_smul]
  apply isMinimal_of_valuation_Δ_eq_of_isMinimal_smul R C⁻¹ hC'
  refine le_antisymm (valuation_Δ_le_of_isMinimal_smul R C⁻¹ hC') ?_
  obtain ⟨J, hJ⟩ := W.exists_smul_eq_quadraticTwistOf_quadraticTwistOf 1 n hu'
  obtain ⟨D, hD⟩ := twist_change T C n
  have horbit : (D * J) • W = (T.minimal R).quadraticTwistOf 1 n := by
    rw [mul_smul, hJ, ← hC]
    exact hD
  have := twist_integral R (T.minimal R) n
  have hv := valuation_Δ_le_of_isMinimal_smul R (D * J) horbit
  rw [twist_valuation R _ he, hu, one_pow, one_mul] at hv
  change _ ≤ valuation K (maximalIdeal R) (W.quadraticTwistOf 1 n).Δ
  rwa [twist_valuation R _ he, hu, one_pow, one_mul]

/-- At good reduction a twist of additive valuation at most one remains minimal. -/
theorem minimal_twist_good (W : WeierstrassCurve K) (hg : W.HasGoodReduction R) {d n : ℤ}
    (he : d = 1 - 4 * n)
    (hb : WithZero.exp (-1) ≤ valuation K (maximalIdeal R) (d : K)) :
    IsMinimal R (W.quadraticTwistOf 1 n) := by
  have := hg.toIsMinimal
  have := twist_integral R W n
  apply isMinimal_of_exp_neg_twelve_lt_valuation_Δ R
  rw [twist_valuation R _ he, hg.goodReduction, mul_one]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ zero_le hb 6)
  rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp]
  norm_num

end Local

#print axioms twist_change
#print axioms twist_reduction
#print axioms minimal_twist_unit
#print axioms minimal_twist_good

end PrimeTwists.TwistCoefficients

end
