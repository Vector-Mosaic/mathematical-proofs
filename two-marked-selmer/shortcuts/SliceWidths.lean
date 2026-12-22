import Mathlib

/-! # The four opposite pairs of slice widths -/

noncomputable section
namespace SliceWidths

/-- Contribution of a width and its reciprocal. -/
def pair (w l : ℝ) : ℝ := max 1 (w / l) * max 1 (1 / (w * l))

/-- Transfer the four pairs to a common threshold. -/
private lemma transfer {A l w : ℝ} (hA : 0 < A) (hl : 1 / A ≤ l) (hw : 1 ≤ w) :
    pair w l ≤ max 1 (A / l) * max 1 (w / A) := by
  have pl : 0 < l := lt_of_lt_of_le (by positivity) hl
  have pw : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have h₁ : max 1 (A / l) ≤ max 1 (A / l) * max 1 (w / A) :=
    le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  unfold pair
  rcases le_total (1 / (w * l)) 1 with h | h
  · rw [max_eq_left h, mul_one]
    refine max_le ((le_max_left _ _).trans h₁) ?_
    calc
      w / l = A / l * (w / A) := by field_simp
      _ ≤ _ := mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by positivity)
  · have hm : w * l ≤ 1 := by simpa using (le_div_iff₀ (mul_pos pw pl)).mp h
    have hwl : l ≤ w := (le_mul_of_one_le_left pl.le hw).trans (hm.trans hw)
    have hAl : 1 / l ≤ A := by
      rw [div_le_iff₀ pl, mul_comm]
      exact (div_le_iff₀ hA).mp hl
    rw [max_eq_right h, max_eq_right (show 1 ≤ w / l from
      (le_div_iff₀ pl).mpr (by simpa using hwl))]
    calc
      w / l * (1 / (w * l)) = 1 / l / l := by field_simp
      _ ≤ A / l := div_le_div_of_nonneg_right hAl pl.le
      _ ≤ _ := (le_max_right _ _).trans h₁

/-- Only initial products can occur when the widths are decreasing. -/
private lemma initial {a b c d X B : ℝ} (hab : b ≤ a) (hbc : c ≤ b) (hcd : d ≤ c)
    (h₀ : 1 / X ≤ B) (h₁ : a / X ≤ B) (h₂ : a * b / X ≤ B)
    (h₃ : a * b * c / X ≤ B) (h₄ : a * b * c * d / X ≤ B) :
    max 1 a * max 1 b * max 1 c * max 1 d / X ≤ B := by
  rcases le_total d 1 with hd | hd
  · rw [max_eq_left hd, mul_one]
    rcases le_total c 1 with hc | hc
    · rw [max_eq_left hc, mul_one]
      rcases le_total b 1 with hb | hb
      · rw [max_eq_left hb, mul_one]
        rcases max_choice (1 : ℝ) a with h | h
        · rwa [h]
        · rwa [h]
      · rwa [max_eq_right hb, max_eq_right (hb.trans hab)]
    · have hb := hc.trans hbc
      rwa [max_eq_right hc, max_eq_right hb, max_eq_right (hb.trans hab)]
  · have hc := hd.trans hcd
    have hb := hc.trans hbc
    rwa [max_eq_right hd, max_eq_right hc, max_eq_right hb, max_eq_right (hb.trans hab)]

/-- The ordered scales of the three reduced slots determine four reciprocal
pairs. The last maximum separates the four terms used in dyadic summation. -/
theorem slice_bound {A x y z l : ℝ}
    (hA : 1 ≤ A) (hz : 1 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) (hxA : x ≤ A^2)
    (hl : 1 / A ≤ l) :
    pair (x*y*z) l * pair (x*y/z) l * pair (x*z/y) l *
        pair (max (x/(y*z)) (y*z/x)) l / (x^2*y^2) ≤
      (max 1 (A/l))^4 * max (1/(x*y)^2)
        (max (1/A) (max ((x/(A^2*y))^2) ((z/A^2)^2))) := by
  have pA : 0 < A := zero_lt_one.trans_le hA
  have pz : 0 < z := zero_lt_one.trans_le hz
  have py : 0 < y := pz.trans_le hzy
  have px : 0 < x := py.trans_le hyx
  have h₄ : 1 ≤ max (x/(y*z)) (y*z/x) := by
    rcases le_total (y*z) x with h | h
    · exact le_max_of_le_left ((le_div_iff₀ (by positivity)).mpr (by simpa using h))
    · exact le_max_of_le_right ((le_div_iff₀ px).mpr (by simpa using h))
  have hz₂ : 1 ≤ z^2 := one_le_pow₀ hz
  have h₃ : max (x/(y*z)) (y*z/x) ≤ x*z/y := by
    apply max_le
    · field_simp
      exact hz₂
    · field_simp
      exact pow_le_pow_left₀ py.le hyx 2
  have h₂ : x*z/y ≤ x*y/z := by
    field_simp
    exact pow_le_pow_left₀ pz.le hzy 2
  have h₁ : x*y/z ≤ x*y*z := by
    field_simp
    exact hz₂
  let B := max (1/(x*y)^2) (max (1/A) (max ((x/(A^2*y))^2) ((z/A^2)^2)))
  have hB : 1/A ≤ B := le_max_of_le_right (le_max_left _ _)
  have hh : 1 ≤ x*z/y := h₄.trans h₃
  have hk : 1 ≤ x*y/z := hh.trans h₂
  let K := max 1 (A/l)
  let a := x*y*z/A
  let b := x*y/z/A
  let c := x*z/y/A
  let d := max (x/(y*z)) (y*z/x) / A
  calc
    _ ≤ K * max 1 a * (K * max 1 b) * (K * max 1 c) * (K * max 1 d) / (x^2*y^2) := by
      have p (w : ℝ) : 0 ≤ pair w l := by unfold pair; positivity
      gcongr <;> try exact p _
      · exact transfer pA hl (hk.trans h₁)
      · exact transfer pA hl hk
      · exact transfer pA hl hh
      · exact transfer pA hl h₄
    _ = K^4 * (max 1 a * max 1 b * max 1 c * max 1 d / (x^2*y^2)) := by ring
    _ ≤ K^4 * B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply initial (div_le_div_of_nonneg_right h₁ pA.le)
        (div_le_div_of_nonneg_right h₂ pA.le) (div_le_div_of_nonneg_right h₃ pA.le)
      · rw [← mul_pow]
        exact le_max_left _ _
      · refine le_trans ?_ hB
        field_simp
        exact hzy.trans (le_mul_of_one_le_left py.le ((hz.trans hzy).trans hyx))
      · refine le_trans ?_ hB
        field_simp
        exact hA
      · refine le_trans ?_ hB
        field_simp
        rw [mul_comm y]
        exact mul_le_mul hxA hzy pz.le (sq_nonneg A)
      · refine le_max_of_le_right (le_max_of_le_right ?_)
        rcases max_choice (x/(y*z)) (y*z/x) with h | h <;> rw [h]
        · apply le_max_of_le_left
          field_simp
          exact le_rfl
        · apply le_max_of_le_right
          field_simp
          exact le_rfl

#print axioms slice_bound

end SliceWidths
