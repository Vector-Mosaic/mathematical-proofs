import XBase
import RankWitness
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz

/-!
# Arithmetic of the marked curve of conductor eleven

The minimal equation is y² + y = x³ − x². On the short model the
two-division cubic has no root modulo five. On the twist by thirteen
a rational point with nonintegral abscissa witnesses positive rank.
-/

noncomputable section
namespace PrimeTwists.Marked11
open WeierstrassCurve UniqueFactorizationMonoid
open scoped Classical WeierstrassCurve

private def integral11 : WeierstrassCurve ℤ := ⟨0, -1, 1, 0, 0⟩

private theorem disc11 : integral11.Δ = -11 := by
  norm_num [integral11, Δ, b₂, b₄, b₆, b₈]

private theorem c4_11 : integral11.c₄ = 16 := by
  norm_num [integral11, c₄, b₂, b₄]

private instance : (integral11.baseChange ℚ).IsElliptic := by
  rw [isElliptic_iff, WeierstrassCurve.baseChange, map_Δ, disc11]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private def change11 : VariableChange ℚ := ⟨Units.mk0 6 (by norm_num), -12, 0, 108⟩

private theorem change11_model : change11 • E.model = integral11.baseChange ℚ := by
  ext <;> norm_num [change11, E, ShortCurve.model, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, integral11,
    WeierstrassCurve.baseChange]

/-- The minimal discriminant is −11 and the bad reduction is multiplicative. -/
theorem conductor_eq : conductor E = 11 := by
  have hc : IsCoprime integral11.Δ integral11.c₄ := by
    rw [disc11, c4_11, Int.isCoprime_iff_gcd_eq_one]
    norm_num
  have hmin := isGlobalMinimal_baseChange_of_isCoprime integral11 hc (K := ℚ)
  have hs : IsSemistable ℤ (integral11.baseChange ℚ) :=
    isSemistable_baseChange_of_isCoprime integral11 hc
  have hΔ : algebraMap ℤ ℚ integral11.Δ = (integral11.baseChange ℚ).Δ := by
    rw [WeierstrassCurve.baseChange, map_Δ]
  have hp : Prime (Ideal.span {(11 : ℤ)}) :=
    Ideal.prime_span_singleton_iff.mpr (by norm_num)
  rw [conductor, ← algorithmicConductor_smul ℤ change11 E.model]
  rw! [change11_model]
  rw [(isSemistable_iff_algorithmicConductor_eq_radical _).mp hs,
    minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal hmin hΔ, disc11,
    Ideal.span_singleton_neg, radical_of_prime hp]
  simp [Ideal.absNorm_span_singleton]

private theorem infinite13 (W : WeierstrassCurve ℚ)
    (he : W = (shortCurve (-73008 : ℤ) 18032976).baseChange ℚ)
    (hn : W.toAffine.Nonsingular (537 / 4) (-26109 / 8)) :
    addOrderOf (Affine.Point.some _ _ hn) = 0 := by
  subst W
  rw [addOrderOf_eq_zero_iff]
  intro ht
  obtain ⟨x, _, hx, _⟩ := lutz_nagell (-73008) 18032976 hn ht
  have h4 : x * 4 = 537 := by
    exact_mod_cast (eq_div_iff (by norm_num : (4 : ℚ) ≠ 0)).mp hx
  omega

/-- The point (537/4, −26109/8) has infinite order by Nagell–Lutz. -/
theorem rank13 : 0 < (E.twist 13 (by norm_num)).rank := by
  let B := E.twist 13 (by norm_num)
  have hn : B.model.toAffine.Nonsingular (537 / 4) (-26109 / 8) := by
    rw [ShortCurve.nonsingular_iff]
    norm_num [B, E, ShortCurve.twist]
  refine Varying.rank_of_nontorsion B (.some _ _ hn) (infinite13 _ ?_ hn)
  apply WeierstrassCurve.ext <;>
    norm_num [B, E, ShortCurve.model, ShortCurve.twist, shortCurve,
      WeierstrassCurve.baseChange, WeierstrassCurve.map]

private theorem no_two_aux (W : WeierstrassCurve ℚ)
    (he : W = (shortCurve (-432 : ℤ) 8208).baseChange ℚ)
    (P : W.toAffine.Point) (h : 2 • P = 0) : P = 0 := by
  subst W
  rcases P with _ | ⟨x,y,hn⟩
  · rfl
  have hy := y_eq_zero_of_order_two two_ne_zero hn h
  obtain ⟨a, _, hx, _⟩ := lutz_nagell (-432) 8208 hn
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide, h⟩)
  have heq := hn.1
  rw [Affine.equation_iff, hy, ← hx] at heq
  norm_num [shortCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    WeierstrassCurve.toAffine] at heq
  have ha : a^3 - 432*a + 8208 = 0 := by
    have : (a : ℚ)^3 - 432*a + 8208 = 0 := by linarith
    exact_mod_cast this
  have hm := congrArg (Int.castRingHom (ZMod 5)) ha
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] at hm
  have h5 : ∀ b : ZMod 5, b^3 - 432*b + 8208 ≠ 0 := by decide
  exact (h5 _ hm).elim

/-- A rational point annihilated by two must be the identity. -/
theorem no_two (P : E.model.toAffine.Point) (h : 2 • P = 0) : P = 0 := by
  refine no_two_aux _ ?_ P h
  apply WeierstrassCurve.ext <;>
    norm_num [E, ShortCurve.model, shortCurve, WeierstrassCurve.baseChange,
      WeierstrassCurve.map]

/-- In particular the j-invariant has a pole at eleven. -/
theorem j_value : E.model.j = -4096 / 11 := by
  rw [j_eq]
  norm_num [E, ShortCurve.model, Δ, c₄, b₂, b₄, b₆, b₈]

theorem j_not_integral : ¬ IsIntegral ℤ E.model.j := by
  intro hi
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (a : ℚ) = E.model.j at ha
  rw [j_value, eq_div_iff (by norm_num : (11 : ℚ) ≠ 0)] at ha
  have : a * 11 = -4096 := by exact_mod_cast ha
  omega

#print axioms j_value
#print axioms j_not_integral
#print axioms conductor_eq
#print axioms rank13
#print axioms no_two

end PrimeTwists.Marked11
