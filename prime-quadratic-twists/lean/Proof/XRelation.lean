import XGaps

/-!
# The equation of the normalized marking at level eleven

Eliminate the fifth coordinate from the two translated gap products.
The first five abscissae are distinct, so all cancellations hold
in positive characteristic as well. Doubling the marking permutes
these abscissae before the new normalization.
-/

noncomputable section
namespace PrimeTwists.Marked11
open WeierstrassCurve.Affine
open scoped WeierstrassCurve

variable {K : Type} [Field K]

private theorem fifth_of_product {a b c : K} (ha : a ≠ 0) (ha' : a ≠ 1) (hb : b ≠ 0)
    (h : c * a * b^2 = c4 a b * (1-b)) : c = a * (1-b) / (b * (1-a)) := by
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr ha'.symm
  have he : c * a * b^2 * (1-a) = b * a^2 * (1-b) := by
    rw [h, c4, mul_right_comm, div_mul_cancel₀ _ hn]
  apply (eq_div_iff (mul_ne_zero hb hn)).mpr
  apply mul_left_cancel₀ (mul_ne_zero ha hb)
  linear_combination he

private theorem equation_of_product {a b c : K} (ha : a ≠ 0) (ha' : a ≠ 1) (hb : b ≠ 0)
    (hc : c = a * (1-b) / (b * (1-a))) (h : c^3 * b = c4 a b * (1-c)) :
    b^2*a^2 - (1-3*b+4*b^2)*a + b^3 = 0 := by
  have hn : 1-a ≠ 0 := sub_ne_zero.mpr ha'.symm
  rw [hc,c4] at h
  field_simp at h
  linear_combination -h

private theorem renormalize (x y z w : K) (hy : y - w ≠ 0) :
    (x-y)/(z-y) = ((x-w)/(y-w) - 1) / ((z-w)/(y-w) - 1) := by
  rw [← div_self hy, ← sub_div, ← sub_div, div_div_div_cancel_right₀ hy,
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

variable [DecidableEq K] {W : WeierstrassCurve K} {T : W.toAffine.Point}

private theorem double_gap (ht : addOrderOf T = 11) {j k : ℕ} (hj : j * 2 + k = 11) :
    gap (2 • T) j = (gap T k - 1) / (gap T 4 - 1) := by
  have h : j • (2 • T) = -(k • T) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← mul_smul, ← add_smul, hj, ← ht, addOrderOf_nsmul_eq_zero]
  have h4 : 2 • (2 • T) = 4 • T := (mul_smul (2 : ℕ) 2 T).symm
  unfold gap ratio
  rw [h, Point.xCoord_neg, h4]
  exact renormalize _ _ _ _ (gap_denom_ne T ht)

/-- The fifth normalized abscissa as a rational function of the third and fourth. -/
theorem gap_five (h2 : (2 : K) ≠ 0) (ht : addOrderOf T = 11) :
    gap T 5 = gap T 3 * (1 - gap T 4) / (gap T 4 * (1 - gap T 3)) :=
  fifth_of_product (gap_ne_zero T ht (by decide) (by decide))
    (gap_ne_one T ht (by decide) (by decide))
    (gap_ne_zero T ht (by decide) (by decide)) (gap_relations h2 T ht).1

/-- Every point of order eleven in characteristic different from two
determines a valid pair. -/
theorem valid_mark (h2 : (2 : K) ≠ 0) (ht : addOrderOf T = 11) :
    valid (gap T 3) (gap T 4) := by
  have ha := gap_ne_zero T ht (j := 3) (by decide) (by decide)
  have ha' := gap_ne_one T ht (j := 3) (by decide) (by decide)
  have hb := gap_ne_zero T ht (j := 4) (by decide) (by decide)
  exact ⟨ha,ha',hb,gap_ne_one T ht (by decide) (by decide),
    gap_ne T ht (by decide) (by decide) (by decide),
    equation_of_product ha ha' hb (gap_five h2 ht) (gap_relations h2 T ht).2⟩

/-- Under doubling, the third and fourth multiples become the negatives
of the fifth and third multiples of the original marking. -/
theorem double_mark (h2 : (2 : K) ≠ 0) (ht : addOrderOf T = 11) :
    let a := gap T 3
    let b := gap T 4
    mark (2 • T) = ((a*(1-b)/(b*(1-a)) - 1)/(b-1), (a-1)/(b-1)) := by
  dsimp only [mark]
  rw [double_gap ht (j := 3) (k := 5) (by decide),
    double_gap ht (j := 4) (k := 3) (by decide), gap_five h2 ht]

#print axioms gap_five
#print axioms valid_mark
#print axioms double_mark
end PrimeTwists.Marked11
