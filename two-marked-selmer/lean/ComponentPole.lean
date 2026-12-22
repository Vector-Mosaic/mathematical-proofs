import ComponentModel
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular

/-! # The formal kernel after one change of scale

Separate a change of variables into its integral part and a pure scale.
A pole of x has order at least two. After undoing a single scale, x is
still a pole or is a unit. Either way the point avoids the cusp.
-/

open WeierstrassCurve ValuativeRel
open scoped Classical

noncomputable section

namespace TwoMarked.Component

variable {p : ℕ} [Fact p.Prime]

open IsDiscreteValuationRing

local notation "K" => ℚ_[p]
local notation "v" => valuation K
local notation "O" => Valuation.valuationSubring (valuation ℚ_[p])


open WithZero IsLocalRing

/-- A change of variables with just its scale, without a translation or shear. -/
def homothety (U : Kˣ) : VariableChange K := ⟨U, 0, 0, 0⟩

/-- Scale the five coefficients by the respective weights. -/
def weighted (u : O) (W : WeierstrassCurve O) : WeierstrassCurve O :=
  ⟨u * W.a₁, u ^ 2 * W.a₂, u ^ 3 * W.a₃, u ^ 4 * W.a₄, u ^ 6 * W.a₆⟩

theorem weighted_baseChange {W : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O W]
    {U : Kˣ} {u : O} (hu : algebraMap O K u = U) :
    (weighted u (integralModel O W)).baseChange K = (homothety U)⁻¹ • W := by
  change (u : K) = (U : K) at hu
  ext <;> simp [weighted, baseChange, WeierstrassCurve.map, homothety, VariableChange.inv_def,
    variableChange_def, hu]

theorem integral_part {W : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O W]
    (C : VariableChange K) [WeierstrassCurve.IsIntegral O (C • W)]
    {u : O} (hu : algebraMap O K u = C.u) :
    ∃ D : VariableChange O, homothety C.u • (D.baseChange K • W) = C • W := by
  have : WeierstrassCurve.IsIntegral O ((homothety C.u)⁻¹ • (C • W)) :=
    ⟨_, (weighted_baseChange (W := C • W) hu).symm⟩
  have hU : algebraMap O K ((1 : Oˣ) : O) = ((homothety C.u)⁻¹ * C).u := by
    simp [homothety, VariableChange.inv_def, VariableChange.mul_def]
  obtain ⟨D, hD⟩ := variableChange_integral_of_u_integral (W := W)
    (mul_smul (homothety C.u)⁻¹ C W) hU
  exact ⟨D, by rw [hD, mul_smul, smul_inv_smul]⟩

private theorem prime_mulValuation : Padic.mulValuation (p : K) = exp (-1) := by
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp [hp]

theorem uniformizer_mulValuation {u : O} (hu : Irreducible u) :
    Padic.mulValuation (u : K) = exp (-1) := by
  have hp : Irreducible (p : O) := TauCeti.Padic.irreducible_natCast_self p
  obtain ⟨w, hw⟩ : Associated (p : O) u :=
    (addVal_eq_iff_associated _ _).mp ((addVal_uniformizer hp).trans (addVal_uniformizer hu).symm)
  have h₀ : v (w : O) = 1 := by
    have hn := (IsLocalRing.notMem_maximalIdeal (x := (w : O))).mpr w.isUnit
    rw [Valuation.mem_maximalIdeal_iff, not_lt] at hn
    exact (((valuation K).mem_valuationSubring_iff _).mp (w : O).property).antisymm hn
  have h₁ : Padic.mulValuation ((w : O) : K) = 1 := by
    exact (ValuativeRel.isEquiv v Padic.mulValuation).eq_one_iff_eq_one.mp h₀
  rw [← hw]
  change Padic.mulValuation (((p : O) : K) * ((w : O) : K)) = _
  rw [map_mul, h₁, mul_one]
  simpa using (prime_mulValuation (p := p))

/-- On an integral equation a pole of x has order at least two. Multiplication by
the square of a uniformizer therefore leaves an x of norm at least one. -/
theorem scaled_pole {E : WeierstrassCurve K} [hE : WeierstrassCurve.IsIntegral O E]
    {u : O} (hu : Irreducible u) {x y : K} (h : E.toAffine.Equation x y)
    (hx : 1 < v x) : 1 ≤ v ((u : K) ^ 2 * x) := by
  have he := ValuativeRel.isEquiv v (Padic.mulValuation (p := p))
  have hi : WeierstrassCurve.IsIntegral (Padic.mulValuation (p := p)).valuationSubring E := by
    exact Eq.mp (congrArg (fun R : ValuationSubring K => WeierstrassCurve.IsIntegral R E)
      ((Valuation.isEquiv_iff_valuationSubring _ _).mp he)) hE
  have h₂ : exp (2 : ℤ) ≤ Padic.mulValuation x := by
    by_contra! hlt
    have hb := (Affine.valuation_x_le_one_and_valuation_y_le_one_of_valuation_x_lt_exp_two
      Padic.mulValuation h hlt).1
    exact (he.one_lt_iff_one_lt.mp hx).not_ge hb
  rw [← not_lt, he.lt_one_iff_lt_one, not_lt, map_mul, map_pow, uniformizer_mulValuation hu]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂ zero_le)
  rw [← exp_nsmul, ← exp_add]
  norm_num


/-- Undoing a uniformizer scale produces a singularity at the origin of the special fiber. -/
theorem origin_singular {W : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O W]
    {U : Kˣ} [WeierstrassCurve.IsIntegral O (homothety U • W)]
    {u : O} (hu : algebraMap O K u = U) (hu' : Irreducible u) :
    ((integralModel O W).map (residue O)).toAffine.IsSingular 0 0 := by
  have h₀ : residue O u = 0 := (residue_eq_zero_iff u).mpr
    (by rw [hu'.maximalIdeal_eq, Ideal.mem_span_singleton])
  have h₁ := weighted_baseChange (W := homothety U • W) hu
  rw [inv_smul_smul] at h₁
  rw [integralModel_eq_of_baseChange_eq h₁, Affine.isSingular_zero]
  simp [weighted, WeierstrassCurve.map, h₀]

theorem nonsingular_of_x_ge_one {W : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O W]
    (hs : ((integralModel O W).map (residue O)).toAffine.IsSingular 0 0)
    {x y : K} (h : W.toAffine.Nonsingular x y) (hx : 1 ≤ v x) :
    Affine.Point.some x y h ∈ Affine.nonsingularReduction v W.toAffine := by
  rcases hx.eq_or_lt with he | hl
  · rw [Affine.some_mem_nonsingularReduction_iff v h he.ge]
    apply Affine.nonsingular_of_isSingular_zero hs
    · apply Affine.Equation.map
      exact (Affine.equation_integralModel_iff v).mpr h.left
    · rw [Ne, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
      exact he.le.not_gt
  · exact Affine.mem_nonsingularReduction_of_one_lt v hl

/-- For a single scale step the formal kernel of the new model maps into the
smooth subgroup of the old model. At a pole of exact order two this uses that
the new x-coordinate is a unit, not a pole. -/
theorem smooth_of_kernel {W : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O W]
    {U : Kˣ} [WeierstrassCurve.IsIntegral O (homothety U • W)]
    {u : O} (hu : algebraMap O K u = U) (hu' : Irreducible u)
    (P : (homothety U • W).toAffine.Point) (h : P = 0 ∨ 1 < v P.xCoord) :
    Affine.Point.addEquivVariableChange W (homothety U) P ∈
      Affine.nonsingularReduction v W.toAffine := by
  rcases P with _ | ⟨x, y, hP⟩
  · rw [← Affine.Point.zero_def, map_zero]
    exact zero_mem _
  · have hx : 1 < v x := h.resolve_left (by simp)
    have h₁ := scaled_pole hu' hP.left hx
    have h₂ := origin_singular (W := W) hu hu'
    change Affine.Point.equivVariableChange W (homothety U) _ ∈ _
    rw [Affine.Point.equivVariableChange_some]
    apply nonsingular_of_x_ge_one h₂
    change 1 ≤ v ((U : K) ^ 2 * x + 0)
    change (u : K) = (U : K) at hu
    rwa [add_zero, ← hu]

end TwoMarked.Component
