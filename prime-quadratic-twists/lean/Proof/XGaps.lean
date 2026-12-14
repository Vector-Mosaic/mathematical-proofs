import XDistinct

/-!
# Recovering a Weierstrass equation from a point of order eleven

Translate the abscissa by x(T) and divide by δ = x(2T) − x(T).
Work with the square of the doubled ordinate throughout, so that no
square root of δ is needed. In particular these identities descend to
the given field even when δ is a nonsquare.
-/

noncomputable section
namespace PrimeTwists.Marked11

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve K}

/-- Coefficients in the translated cubic 4X³ + A₄X² + 2B₂X + C₄. -/
private def shiftA (W : WeierstrassCurve K) (e : K) : K := 12 * e + W.b₂
private def shiftB (W : WeierstrassCurve K) (e : K) : K := 6 * e^2 + W.b₂*e + W.b₄
private def shiftC (W : WeierstrassCurve K) (e : K) : K :=
  4 * e^3 + W.b₂*e^2 + 2*W.b₄*e + W.b₆

private def ordinate (W : WeierstrassCurve K) (x y : K) := 2*y + W.a₁*x + W.a₃

omit [DecidableEq K] in
private theorem completed {x y : K} (h : W.toAffine.Equation x y) :
    (ordinate W x y)^2 = shiftC W x := by
  simp only [ordinate, shiftC, b₂, b₄, b₆]
  linear_combination 4 * (equation_iff _ _).mp h

omit [DecidableEq K] in
private theorem shifted {x y : K} (h : W.toAffine.Equation x y) (e : K) :
    (ordinate W x y)^2 =
      4*(x-e)^3 + shiftA W e*(x-e)^2 + 2*shiftB W e*(x-e) + shiftC W e := by
  rw [completed h]
  unfold shiftA shiftB shiftC
  ring

private theorem translated_add {x y e t : K} (hR : W.toAffine.Nonsingular x y)
    (hT : W.toAffine.Nonsingular e t) (hx : x ≠ e) :
    2 * ((Point.some x y hR + Point.some e t hT).xCoord - e) * (x-e)^2 =
      shiftB W e*(x-e) + shiftC W e - ordinate W x y * ordinate W e t := by
  rw [Point.add_of_X_ne hx, Point.xCoord_some, slope_of_X_ne hx]
  let l := (y - t) / (x - e)
  have hl : l * (x-e) = y-t := div_mul_cancel₀ _ (sub_ne_zero.mpr hx)
  simp only [addX, shiftB, shiftC, ordinate, b₂, b₄, b₆]
  linear_combination 2 * (equation_iff ..).mp hR.1 + 2 * (equation_iff ..).mp hT.1 +
    2 * (l*(x-e) + (y-t) + W.a₁*(x-e)) * hl

omit [DecidableEq K] in
private theorem sum_product_aux (h2 : (2 : K) ≠ 0) (X A B C D E U V : K)
    (hX : X ≠ 0) (hD : D^2 = 4*X^3 + A*X^2 + 2*B*X + C) (hE : E^2 = C)
    (hU : 2 * U * X^2 = B*X + C - D*E)
    (hV : 2 * V * X^2 = B*X + C + D*E) :
    (U+V) * X^2 = B*X + C ∧ 4 * U * V * X^2 = B^2 - C * (4*X + A) := by
  constructor
  · apply mul_left_cancel₀ h2
    linear_combination hU + hV
  · apply mul_left_cancel₀ (pow_ne_zero 2 hX)
    linear_combination 2*V*X^2 * hU + (B*X+C-D*E) * hV - E^2*hD -
      (4*X^3+A*X^2+2*B*X+C) * hE

private theorem sum_product_raw (h2 : (2 : K) ≠ 0) (R T : W.toAffine.Point)
    (hR : R ≠ 0) (hT : T ≠ 0) (hx : R.xCoord ≠ T.xCoord) :
    let X := R.xCoord - T.xCoord
    let U := (R+T).xCoord - T.xCoord
    let V := (R-T).xCoord - T.xCoord
    (U+V) * X^2 = shiftB W T.xCoord * X + shiftC W T.xCoord ∧
      4 * U * V * X^2 = (shiftB W T.xCoord)^2 - shiftC W T.xCoord * (4*X + shiftA W T.xCoord) := by
  rcases R with _ | ⟨x,y,hr⟩
  · exact (hR rfl).elim
  rcases T with _ | ⟨e,t,ht⟩
  · exact (hT rfl).elim
  change x ≠ e at hx
  refine sum_product_aux h2 _ _ _ _ _ _ _ _ (sub_ne_zero.mpr hx) (shifted hr.1 e)
    (completed ht.1) (translated_add hr ht hx) ?_
  rw [sub_eq_add_neg (Point.some x y hr), Point.neg_some]
  simp only [Point.xCoord_some]
  rw [translated_add hr _ hx]
  simp only [ordinate, negY]
  ring

omit [DecidableEq K] in
private theorem normalize (h2 : (2 : K) ≠ 0) (X U V A B C d : K) (hd : d ≠ 0)
    (h : (U+V) * X^2 = B*X + C ∧ 4*U*V*X^2 = B^2 - C*(4*X+A)) :
    (U/d + V/d) * (X/d)^2 = 2*(B/(2*d^2))*(X/d) + C/d^3 ∧
      U/d * (V/d) * (X/d)^2 = (B/(2*d^2))^2 - (C/d^3)*(X/d + A/(4*d)) := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2^2 by ring]
    exact pow_ne_zero _ h2
  constructor
  · field_simp
    linear_combination h.1
  · field_simp
    linear_combination 4*h.2

private def delta (T : W.toAffine.Point) : K := (2 • T).xCoord - T.xCoord
private def normA (T : W.toAffine.Point) : K := shiftA W T.xCoord / (4 * delta T)
private def normB (T : W.toAffine.Point) : K := shiftB W T.xCoord / (2 * (delta T)^2)
private def normC (T : W.toAffine.Point) : K := shiftC W T.xCoord / (delta T)^3

private theorem recurrence (h2 : (2 : K) ≠ 0) (T : W.toAffine.Point) (ht : addOrderOf T = 11)
    (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 5) :
    (gap T (j+1) + gap T (j-1)) * (gap T j)^2 = 2*normB T*gap T j + normC T ∧
    gap T (j+1) * gap T (j-1) * (gap T j)^2 =
      (normB T)^2 - normC T * (gap T j + normA T) := by
  have hx : (j • T).xCoord ≠ T.xCoord := by
    simpa only [one_smul] using (xcoord_ne T ht (i := 1) (j := j) le_rfl hj hj').symm
  have hT : T ≠ 0 := by
    simpa only [one_smul] using nsmul_ne T ht (i := 1) le_rfl (by decide)
  have hR := nsmul_ne T ht (i := j) (by omega) hj'
  have h := sum_product_raw h2 (j • T) T hR hT hx
  have hsub : (j - 1) • T = j • T - T := by
    rw [eq_sub_iff_add_eq, ← succ_nsmul, Nat.sub_add_cancel (by omega)]
  unfold gap
  rw [hsub, succ_nsmul]
  exact normalize h2 _ _ _ _ _ _ _ (gap_denom_ne T ht) h

variable (h2 : (2 : K) ≠ 0) (T : W.toAffine.Point) (ht : addOrderOf T = 11)
include h2 ht

private theorem at_two :
    gap T 3 = 2 * normB T + normC T ∧ (normB T)^2 = normC T * (1 + normA T) := by
  have h := recurrence h2 T ht 2 (by decide) (by decide)
  rw [gap_one, gap_two T ht, add_zero, one_pow, mul_one, mul_one, mul_zero, zero_mul] at h
  exact ⟨h.1, (sub_eq_zero.mp h.2.symm)⟩

private theorem gap_product (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 5) :
    gap T (j+1) * gap T (j-1) * (gap T j)^2 = normC T * (1 - gap T j) := by
  rw [(recurrence h2 T ht j hj hj').2, (at_two h2 T ht).2]
  ring

private theorem coefficients :
    normA T = cfA (gap T 3) (gap T 4) ∧ normB T = cfB (gap T 3) (gap T 4) ∧
      normC T = c4 (gap T 3) (gap T 4) := by
  have ha := gap_ne_zero T ht (j := 3) (by decide) (by decide)
  have hb := gap_ne_zero T ht (j := 4) (by decide) (by decide)
  have hd := sub_ne_zero.mpr (gap_ne_one T ht (j := 3) (by decide) (by decide)).symm
  have hC : normC T = c4 (gap T 3) (gap T 4) := by
    have h := gap_product h2 T ht 3 (by decide) (by decide)
    rw [gap_two T ht, mul_one] at h
    exact (eq_div_iff hd).mpr h.symm
  have hB : normB T = cfB (gap T 3) (gap T 4) := by
    rw [cfB, ← hC, eq_div_iff h2]
    linear_combination -(at_two h2 T ht).1
  have hc : normC T ≠ 0 := by
    rw [hC, c4]
    exact div_ne_zero (mul_ne_zero hb (pow_ne_zero _ ha)) hd
  refine ⟨?_, hB, hC⟩
  rw [cfA, ← hB, ← hC, eq_sub_iff_add_eq, eq_div_iff hc]
  linear_combination -(at_two h2 T ht).2

/-- The two closing product relations among the first five abscissas. -/
theorem gap_relations :
    let a := gap T 3
    let b := gap T 4
    let c := gap T 5
    c * a * b^2 = c4 a b * (1-b) ∧ c^3 * b = c4 a b * (1-c) := by
  have h4 := gap_product h2 T ht 4 (by decide) (by decide)
  have h5 := gap_product h2 T ht 5 (by decide) (by decide)
  have h6 : gap T 6 = gap T 5 := by
    have he : ((6 : ℕ) • T : W.toAffine.Point) = -((5 : ℕ) • T) := by
      rw [eq_neg_iff_add_eq_zero, ← add_smul, ← addOrderOf_dvd_iff_nsmul_eq_zero, ht]
    unfold gap
    rw [he, Point.xCoord_neg]
  rw [h6] at h5
  dsimp only
  rw [← (coefficients h2 T ht).2.2]
  refine ⟨h4, ?_⟩
  rw [← h5]
  ring

/-- The normalized coefficients expressed in the original equation. The
constant term is recorded as four times its value. -/
theorem ratio_coefficients :
    let d := (2 • T).xCoord - T.xCoord
    let x := T.xCoord
    let a := gap T 3
    let b := gap T 4
    cfA a b = (12*x + W.b₂) / (4*d) ∧
    cfB a b = (6*x^2 + W.b₂*x + W.b₄) / (2*d^2) ∧
    c4 a b = (4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆) / d^3 := by
  obtain ⟨ha,hb,hc⟩ := coefficients h2 T ht
  exact ⟨ha.symm, hb.symm, hc.symm⟩

/-- Completion of the square and normalization of the abscissa transform
the original cubic to the one recovered from the two gaps. -/
theorem ratio_cubic (x : K) :
    4 * ((2 • T).xCoord - T.xCoord)^3 * poly (gap T 3) (gap T 4) (ratio T x) =
      4*x^3 + W.b₂*x^2 + 2*W.b₄*x + W.b₆ := by
  obtain ⟨ha,hb,hc⟩ := coefficients h2 T ht
  rw [poly, ← ha, ← hb, ← hc]
  have hd := gap_denom_ne T ht
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2^2 by ring]
    exact pow_ne_zero _ h2
  unfold normA normB normC ratio delta shiftA shiftB shiftC
  field_simp
  ring

/-- The formal derivative of the normalized cubic, with its scaling factor. -/
theorem ratio_deriv (x : K) :
    ((2 • T).xCoord - T.xCoord)^2 *
      (3 * (ratio T x)^2 + 2 * cfA (gap T 3) (gap T 4) * ratio T x + cfB (gap T 3) (gap T 4)) =
      3*x^2 + W.b₂*x/2 + W.b₄/2 := by
  obtain ⟨ha,hb,_⟩ := coefficients h2 T ht
  rw [← ha, ← hb]
  have hd := gap_denom_ne T ht
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2^2 by ring]
    exact pow_ne_zero _ h2
  unfold normA normB ratio delta shiftA shiftB
  field_simp
  ring

/-- The normalized Weierstrass equation at any affine point. -/
theorem ratio_equation (x y : K) (h : W.toAffine.Equation x y) :
    (2*y + W.a₁*x + W.a₃)^2 =
      4 * ((2 • T).xCoord - T.xCoord)^3 * poly (gap T 3) (gap T 4) (ratio T x) :=
  (completed h).trans (ratio_cubic h2 T ht x).symm

/-- The sum and product formulas also apply to points outside the cyclic subgroup. -/
theorem ratio_sum_product (R : W.toAffine.Point) (hR : R ≠ 0) (hx : R.xCoord ≠ T.xCoord) :
    let x := ratio T R.xCoord
    let u := ratio T (R+T).xCoord
    let v := ratio T (R-T).xCoord
    let a := gap T 3
    let b := gap T 4
    (u+v) * x^2 = 2*cfB a b*x + c4 a b ∧ u*v*x^2 = c4 a b*(1-x) := by
  have hT : T ≠ 0 := by
    simpa only [one_smul] using nsmul_ne T ht (i := 1) le_rfl (by decide)
  have h := normalize h2 _ _ _ _ _ _ _ (gap_denom_ne T ht) (sum_product_raw h2 R T hR hT hx)
  dsimp only
  rw [← (coefficients h2 T ht).2.1, ← (coefficients h2 T ht).2.2]
  refine ⟨h.1, ?_⟩
  have hp : ratio T (R+T).xCoord * ratio T (R-T).xCoord * (ratio T R.xCoord)^2 =
      (normB T)^2 - normC T * (ratio T R.xCoord + normA T) := h.2
  rw [hp, (at_two h2 T ht).2]
  ring

#print axioms gap_relations
#print axioms ratio_coefficients
#print axioms ratio_cubic
#print axioms ratio_deriv
#print axioms ratio_equation
#print axioms ratio_sum_product

end PrimeTwists.Marked11
