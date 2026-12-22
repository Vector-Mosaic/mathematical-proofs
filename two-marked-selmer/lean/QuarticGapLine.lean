import QuarticGapNode
import NodalLiftMove

/-! # A normalized transformation above a centered node has a unique primitive line -/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit Glue NodalLift

theorem Transforms.scalar {K : Type} [CommRing K] {m : Orbit.Small K} {f g : Q K}
    (h : Transforms m f g) (u : K) : Transforms (u • m) f g := by
  intro x y
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← mul_add, eval_scale,
    Matrix.det_smul, Fintype.card_fin]
  rw [h]
  ring

variable {p : ℕ} [Fact p.Prime]

theorem normalized_pivot {m : Orbit.Small ℚ_[p]} {f g : Q ℚ_[p]}
    (hm : m.det ≠ 0) (hg : Integral g) (h : Transforms m f g)
    (h₀ : ‖m 0 0‖ = 1) (hmax : ∀ i j, ‖m i j‖ ≤ 1) :
    let u := m 0 1 / m 0 0
    ‖(shear f u).a‖ ≤ ‖m.det‖^2 ∧ ‖(shear f u).b‖ ≤ ‖m.det‖ := by
  have hu : m 0 0 ≠ 0 := norm_pos_iff.mp (by rw [h₀]; exact one_pos)
  have hv : ‖m 1 0 / m 0 0‖ ≤ 1 := by rw [norm_div,h₀,div_one]; exact hmax _ _
  have hh := pivot_coeffs hm hg h hu hv
  dsimp only at hh
  rw [norm_div, norm_pow, h₀, one_pow, div_one] at hh
  exact hh

lemma row_integral {m : Orbit.Small ℚ_[p]} (h : ∀ i j, ‖m i j‖ ≤ 1) :
    ∀ i j, ‖rowSwap m i j‖ ≤ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rowSwap,h]

lemma col_integral {m : Orbit.Small ℚ_[p]} (h : ∀ i j, ‖m i j‖ ≤ 1) :
    ∀ i j, ‖colSwap m i j‖ ≤ 1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [colSwap,h]

theorem Centered.strict_top {m : Orbit.Small ℚ_[p]} {f g : Q ℚ_[p]}
    (hf : Centered f) (hm : m.det ≠ 0) (hg : Integral g) (h : Transforms m f g)
    (hmax : ∀ i j, ‖m i j‖ ≤ 1) (hd : ‖m.det‖ < 1) :
    ‖m 0 1‖ < 1 := by
  by_contra! hbad
  have h₁ := le_antisymm (hmax 0 1) hbad
  have H := normalized_pivot (by rwa [colSwap_det,neg_ne_zero]) hg h.col h₁ (col_integral hmax)
  dsimp only at H
  rw [colSwap_det,norm_neg] at H
  have hh : ‖colSwap m 0 1 / colSwap m 0 0‖ ≤ 1 := by
    rw [norm_div,show ‖colSwap m 0 0‖ = 1 from h₁,div_one]
    exact col_integral hmax _ _
  exact hf.no_reverse hh (H.1.trans_lt (pow_lt_one₀ (norm_nonneg _) hd (by decide))) (H.2.trans_lt hd)

theorem Centered.top_line {m : Orbit.Small ℚ_[p]} {f g : Q ℚ_[p]}
    (hf : Centered f) (h2 : ‖(2:ℚ_[p])‖ = 1) (hm : m.det ≠ 0)
    (hint : Integral f) (hg : Integral g) (h : Transforms m f g)
    (h₀ : ‖m 0 0‖ = 1) (hmax : ∀ i j, ‖m i j‖ ≤ 1) (hd : ‖m.det‖ < 1) :
    ∀ i, ‖m i 1‖ ≤ ‖m.det‖ := by
  have ha := hf.strict_top hm hg h hmax hd
  have hh : ‖m 0 1 / m 0 0‖ < 1 := by rwa [norm_div,h₀,div_one]
  have hb := gap hm hint hg h 0 0
  rw [h₀,one_pow,mul_one] at hb
  have hr : ‖disc f‖ ≤ ‖m.det‖ := hb.trans (by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) hd.le)
  have ht := hf.slope_bound hint h2 hh hr (normalized_pivot hm hg h h₀ hmax).2
  rw [norm_div,h₀,div_one] at ht
  intro i
  fin_cases i
  · exact ht
  · change ‖m 1 1‖ ≤ ‖m.det‖
    rw [← one_mul ‖m 1 1‖, ← h₀, ← norm_mul]
    rw [show m 0 0 * m 1 1 = m.det + m 0 1 * m 1 0 by rw [Matrix.det_fin_two]; ring]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_mul]
    exact max_le le_rfl ((mul_le_of_le_one_right (norm_nonneg _) (hmax 1 0)).trans ht)

theorem Centered.line {m : Orbit.Small ℚ_[p]} {f g : Q ℚ_[p]}
    (hf : Centered f) (h2 : ‖(2:ℚ_[p])‖ = 1) (hm : m.det ≠ 0)
    (hint : Integral f) (hg : Integral g) (h : Transforms m f g)
    (hmax : ∀ i j, ‖m i j‖ ≤ 1) (hunit : ∃ i j, ‖m i j‖ = 1) :
    ∀ i, ‖m i 1‖ ≤ ‖m.det‖ := by
  rcases le_or_gt 1 ‖m.det‖ with hd | hd
  · exact fun i => (hmax i 1).trans hd
  obtain ⟨i,j,he⟩ := hunit
  have hms := show (rowSwap m).det ≠ 0 by rwa [rowSwap_det,neg_ne_zero]
  have hds := show ‖(rowSwap m).det‖ < 1 by rwa [rowSwap_det,norm_neg]
  fin_cases i <;> fin_cases j
  · exact hf.top_line h2 hm hint hg h he hmax hd
  · exact False.elim ((hf.strict_top hm hg h hmax hd).ne he)
  · have H := hf.top_line h2 hms hint hg.flipped h.row he (row_integral hmax) hds
    rw [rowSwap_det,norm_neg] at H
    intro a
    fin_cases a
    · exact H 1
    · exact H 0
  · exact False.elim ((hf.strict_top hms hg.flipped h.row (row_integral hmax) hds).ne he)

end TwoMarked.QuarticGap
