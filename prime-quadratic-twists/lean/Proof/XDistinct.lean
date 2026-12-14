import XBase

/-!
# Distinct normalized coordinates of a point of order eleven

For the first five positive multiples equality of abscissae would
force either a positive difference or a positive sum less than eleven
to kill the marked point.
-/

noncomputable section
namespace PrimeTwists.Marked11
open WeierstrassCurve.Affine
open scoped WeierstrassCurve

variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve K}
    (T : W.toAffine.Point) (ht : addOrderOf T = 11)

include ht in
theorem nsmul_ne {i : ℕ} (hi : 1 ≤ i) (hj : i ≤ 5) : i • T ≠ 0 := by
  rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, ht]
  exact Nat.not_dvd_of_pos_of_lt hi (by omega)

include ht in
theorem xcoord_ne {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 5) :
    (i • T).xCoord ≠ (j • T).xCoord := by
  intro he
  rcases Point.eq_or_eq_neg_of_xCoord_eq (nsmul_ne T ht hi (by omega))
    (nsmul_ne T ht (i := j) (by omega) hj) he with h | h
  · apply nsmul_ne T ht (i := j-i) (by omega) (by omega)
    apply add_right_cancel (b := i • T)
    rw [← add_smul, Nat.sub_add_cancel hij.le, zero_add, h]
  · have hz : (i + j) • T = 0 := by rw [add_smul, h, neg_add_cancel]
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [ht] at hd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd

include ht in
theorem gap_denom_ne : (2 • T).xCoord - T.xCoord ≠ 0 := by
  apply sub_ne_zero.mpr
  simpa only [one_smul] using (xcoord_ne T ht (i := 1) (j := 2)
    (by decide) (by decide) (by decide)).symm

include ht in
theorem gap_ne {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 5) :
    gap T i ≠ gap T j := by
  intro he
  exact xcoord_ne T ht hi hij hj (sub_left_inj.mp
    ((div_left_inj₀ (gap_denom_ne T ht)).mp he))

theorem gap_one : gap T 1 = 0 := by simp [gap, ratio]

include ht in
theorem gap_two : gap T 2 = 1 := div_self (gap_denom_ne T ht)

include ht in
theorem gap_ne_zero {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ 5) : gap T j ≠ 0 := by
  rw [← gap_one T]
  exact (gap_ne T ht (i := 1) (by decide) hj hj').symm

include ht in
theorem gap_ne_one {j : ℕ} (hj : 3 ≤ j) (hj' : j ≤ 5) : gap T j ≠ 1 := by
  rw [← gap_two T ht]
  exact (gap_ne T ht (i := 2) (by decide) hj hj').symm

#print axioms nsmul_ne
#print axioms xcoord_ne
#print axioms gap_denom_ne
#print axioms gap_ne
#print axioms gap_one
#print axioms gap_two
#print axioms gap_ne_zero
#print axioms gap_ne_one
end PrimeTwists.Marked11
