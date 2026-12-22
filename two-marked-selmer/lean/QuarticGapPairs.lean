import QuarticGapFactor
import OrbitKernel

/-! # The six pair coefficients force equality of all four gaps -/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit Glue NodalLift
variable {p : ℕ} [Fact p.Prime]

/-- A unit transformation in each slot, without a restriction on their product. -/
lemma integral_transform {U : Tuple p} {B : Mat ℚ_[p]}
    (hu : ∀ i, LocalUnit (U i)) (hb : LocalLift.integral B) :
    LocalLift.integral (transform U B) :=
  mat_mul_integral (mat_mul_integral (pair_integral (hu 0) (hu 1)) hb)
    fun i j => pair_integral (hu 2) (hu 3) j i

lemma diag_transform_bound {U : Tuple p} {u t : Fin 4 → ℚ_[p]}
    {B : Mat ℚ_[p]} {g : G' ℚ_[p]}
    (hu : ∀ i, LocalUnit (U i))
    (hf : ∀ i, U i * diag (t i) = u i • g.val i)
    (hout : LocalLift.integral (g • B)) (a b : Fin 4) :
    ‖transform (fun i => diag (t i)) B a b‖ ≤ ‖∏ i, u i‖ := by
  have hh : U⁻¹ * (fun i => u i • g.val i) = fun i => diag (t i) := by
    funext i
    have hi : IsUnit (U i).det := isUnit_iff_ne_zero.mpr
      (norm_pos_iff.mp (by rw [(hu i).2]; exact one_pos))
    rw [Pi.mul_apply, Pi.inv_apply, ← hf, ← mul_assoc, Matrix.nonsing_inv_mul _ hi, one_mul]
  rw [← hh,transform_mul,transform_smul]
  have hi : LocalLift.integral (transform U⁻¹ (transform g.val B)) :=
    integral_transform (fun i => (hu i).inv) hout
  have he : transform U⁻¹ ((∏ i, u i) • transform g.val B) =
      (∏ i, u i) • transform U⁻¹ (transform g.val B) := by
    rw [transform, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [he,Matrix.smul_apply,smul_eq_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hi a b)

lemma diag_prod {U : Tuple p} {u t : Fin 4 → ℚ_[p]} {g : G' ℚ_[p]}
    (hu : ∀ i, LocalUnit (U i))
    (hf : ∀ i, U i * diag (t i) = u i • g.val i) :
    ∏ i, ‖t i‖ = ‖∏ i, u i‖^2 := by
  have h (i : Fin 4) : ‖t i‖ = ‖u i ^ 2 * (g.val i).det‖ := by
    have hh := congrArg (fun m => ‖Matrix.det m‖) (hf i)
    simpa only [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin,
      show (diag (t i)).det = t i by simp [diag, Matrix.det_fin_two], norm_mul, (hu i).2,
      one_mul] using hh
  simp_rw [h]
  rw [← norm_prod,Finset.prod_mul_distrib,← factor_eq_prod,g.property,mul_one,
      Finset.prod_pow,norm_pow]

lemma diag_pair_mixed {F : Type} [Field F] (s t : F) :
    pair (diag s) (diag t) = Matrix.diagonal ![1,t,s,s*t] := by
  ext i j
  rw [Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [pair, hi, lo, diag]

lemma diag_entry {F : Type} [Field F] (t : Fin 4 → F) (B : Mat F) (a b : Fin 4) :
    transform (fun i => diag (t i)) B a b =
      ![1,t 1,t 0,t 0*t 1] a * B a b * ![1,t 3,t 2,t 2*t 3] b := by
  rw [transform,diag_pair_mixed,diag_pair_mixed,Matrix.diagonal_transpose,
    Matrix.mul_diagonal,Matrix.diagonal_mul]

lemma complementary {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (h : x*y = z^2)
    (hxz : x ≤ z) (hyz : y ≤ z) : x = z := by
  apply le_antisymm hxz
  apply le_of_mul_le_mul_right _ hz
  rw [← sq,← h]
  exact mul_le_mul_of_nonneg_left hyz hx

theorem pair_balance {a b c d r : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hr : 0 < r) (hprod : a*b*c*d = r^2) (hab : a*b ≤ r) (hac : a*c ≤ r)
    (had : a*d ≤ r) (hbc : b*c ≤ r) (hbd : b*d ≤ r) (hcd : c*d ≤ r) :
    a = b ∧ a = c ∧ a = d := by
  have hab' := complementary (mul_nonneg ha.le hb.le) hr (by linarith only [hprod]) hab hcd
  have hac' := complementary (mul_nonneg ha.le hc.le) hr (by linarith only [hprod]) hac hbd
  have had' := complementary (mul_nonneg ha.le hd.le) hr (by linarith only [hprod]) had hbc
  have hbc' := complementary (mul_nonneg hb.le hc.le) hr (by linarith only [hprod]) hbc had
  have he := mul_right_cancel₀ hc.ne' (hac'.trans hbc'.symm)
  exact ⟨he,he.trans (mul_left_cancel₀ ha.ne' (hab'.trans hac'.symm)),
    he.trans (mul_left_cancel₀ ha.ne' (hab'.trans had'.symm))⟩

def PairUnits (B : Mat ℚ_[p]) : Prop :=
  ‖B 0 3‖ = 1 ∧ ‖B 1 1‖ = 1 ∧ ‖B 1 2‖ = 1 ∧ ‖B 2 1‖ = 1 ∧ ‖B 2 2‖ = 1 ∧ ‖B 3 0‖ = 1

theorem same_gap {U : Tuple p} {u t : Fin 4 → ℚ_[p]}
    {B : Mat ℚ_[p]} {g : G' ℚ_[p]}
    (hU : ∀ i, LocalUnit (U i))
    (hu : ∀ i, u i ≠ 0) (ht : ∀ i, t i ≠ 0)
    (hf : ∀ i, U i * diag (t i) = u i • g.val i)
    (hout : LocalLift.integral (g • B)) (hpairs : PairUnits B) : ∀ i, ‖t i‖ = ‖t 0‖ := by
  have hp := diag_prod hU hf
  rw [Fin.prod_univ_four] at hp
  have h := diag_transform_bound hU hf hout
  have hr : 0 < ‖∏ i, u i‖ := norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hu i)
  have ht' (i) := norm_pos_iff.mpr (ht i)
  obtain ⟨h03,h11,h12,h21,h22,h30⟩ := hpairs
  have H := pair_balance (ht' 0) (ht' 1) (ht' 2) (ht' 3) hr hp
    (by simpa [diag_entry,h30] using h 3 0)
    (by simpa [diag_entry,h22] using h 2 2)
    (by simpa [diag_entry,h21] using h 2 1)
    (by simpa [diag_entry,h12] using h 1 2)
    (by simpa [diag_entry,h11] using h 1 1)
    (by simpa [diag_entry,h03] using h 0 3)
  intro i
  fin_cases i
  · rfl
  · exact H.1.symm
  · exact H.2.1.symm
  · exact H.2.2.symm

end TwoMarked.QuarticGap
