import MTClasses

/-!
# Periodic twists on the squarefree support

The convolution is summed using disjoint residue classes in the first
divisor. This preserves the linear dependence on the period in the
ordinary periodic L-series bound.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

namespace PeriodicSF

variable {E : ShortCurve} {b : ℕ → ℝ} {r : ℕ} [NeZero r]
  {t : ℂ} {L : ZMod r → ℂ → ℂ}


theorem combine_hasSum (hb : Majorizes E b) (hs : Summable b)
    {h : ℕ → ℂ} (hh : Function.Periodic h r) (ht : 2 < t.re)
    (hL : ∀ j : ZMod r, LSeriesHasSum
      (fun k => coeffE E k * h (j.val * k)) (3/2 + t) (L j t)) :
    HasSum (fun k : ℕ => if Squarefree k then modified E t k * h k *
      (k : ℂ)^(-(3/2+t)) else 0) (∑ j : ZMod r, piece E j t * L j t) := by
  have hsum := hasSum_sum (s := Finset.univ)
    (f := fun j : ZMod r => LSeries.term (LSeries.convolution (sel j (c E t))
      (fun k => coeffE E k * h (j.val * k))) (3/2+t))
    (a := fun j => piece E j t * L j t)
    (fun j _ => (piece_hasSum j hb hs (by linarith : -1/8 < t.re)).convolution (hL j))
  refine hsum.congr_fun fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [not_squarefree_zero]
  simp only [LSeries.term_of_ne_zero hk]
  rw [← Finset.sum_div, classes_convolution E t hh, Complex.cpow_neg]
  split
  · simp only [div_eq_mul_inv]
  · simp

theorem combine_norm (hb : Majorizes E b) (hs : Summable b)
    {C : ℝ} (hC : 0 < C) (ht : -1/8 < t.re)
    (hL : ∀ j : ZMod r, ‖L j t‖ ≤ C * (r : ℝ)) :
    ‖∑ j : ZMod r, piece E j t * L j t‖ ≤ ((1 + ∑' d, b d) * C) * (r : ℝ) := by
  calc
    _ ≤ ∑ j : ZMod r, ‖piece E j t * L j t‖ := norm_sum_le _ _
    _ ≤ ∑ j : ZMod r, (∑' d, sel j b d) * (C * (r : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (piece_norm j hb hs ht) (hL j) (norm_nonneg _)
        ((norm_nonneg _).trans (piece_norm j hb hs ht))
    _ = (∑' d, b d) * (C * (r : ℝ)) := by rw [← Finset.sum_mul, sum_sel hb hs]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end PeriodicSF
open PeriodicSF

variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ}


/-- The squarefree series, with summability on the initial half-plane. -/
theorem squarefree_L_hasSum (hmod : ModularInput N w) (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ h : ℕ → ℂ, Function.Periodic h r →
      (∀ n, ‖h n‖ ≤ 1) → ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {t | -1/8 < t.re} ∧
      (∀ t : ℂ, 2 < t.re → HasSum (fun k : ℕ => if Squarefree k then
        modified E t k * h k * (k : ℂ)^(-(3/2+t)) else 0) (L t)) ∧
      (∀ t : ℂ, -1/8 < t.re → ‖t‖ < 201 → ‖L t‖ ≤ C * (r : ℝ)) := by
  obtain ⟨C, hC, hper⟩ := periodic_L hmod E
  obtain ⟨b, hs, hb⟩ := c_majorant E
  change Majorizes E b at hb
  have hb₀ : 0 ≤ ∑' d, b d := tsum_nonneg hb.nonneg
  refine ⟨(1 + ∑' d, b d) * C, by positivity, ?_⟩
  intro r hr h hh hbound
  let : NeZero r := ⟨hr.ne'⟩
  choose L ha hL hn using fun j : ZMod r =>
    hper r hr (fun k => h (j.val * k)) (dilate hh _) (fun _ => hbound _)
  refine ⟨fun t => ∑ j : ZMod r, piece E j t * L j t, ?_, ?_, ?_⟩
  · refine Finset.analyticOnNhd_fun_sum (f := fun j t => piece E j t * L j t) _
      (fun j _ => (piece_analytic j hb hs).mul ?_)
    intro t ht
    change -1/8 < t.re at ht
    exact ha j t (by change -1/4 < t.re; linarith)
  · intro t ht
    exact combine_hasSum hb hs hh ht (fun j => hL j t ht)
  · intro t ht ht'
    exact combine_norm hb hs hC ht (fun j => hn j t ht.le (by linarith))

/-- Squarefree correction preserves the bound linear in the period. -/
theorem squarefree_L (hmod : ModularInput N w) (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ h : ℕ → ℂ, Function.Periodic h r →
      (∀ n, ‖h n‖ ≤ 1) → ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {t | -1/8 < t.re} ∧
      (∀ t : ℂ, 2 < t.re → L t = ∑' k : ℕ, if Squarefree k then
        modified E t k * h k * (k : ℂ)^(-(3/2+t)) else 0) ∧
      (∀ t : ℂ, -1/8 < t.re → ‖t‖ < 201 → ‖L t‖ ≤ C * (r : ℝ)) := by
  obtain ⟨C, hC, hper⟩ := squarefree_L_hasSum hmod E
  refine ⟨C, hC, ?_⟩
  intro r hr h hh hbound
  obtain ⟨L, ha, hL, hn⟩ := hper r hr h hh hbound
  exact ⟨L, ha, fun t ht => (hL t ht).tsum_eq.symm, hn⟩

#print axioms squarefree_L_hasSum
#print axioms squarefree_L

end PrimeTwists.Moment
