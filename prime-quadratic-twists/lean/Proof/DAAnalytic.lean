import DATot
import MACoeff

/-!
# Analyticity of the diagonal

On each half-plane Re(t) ≥ δ > 0, take ε = δ/2 in the bound on modified
coefficients. After division by r^(2+2 Re(t)) this gives a uniform bound
C r^(-1-δ). The Euler factors have norm at most one.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

private theorem square_majorant (E : ShortCurve) {δ C : ℝ} (hC : 0 < C)
    {t : ℂ} (ht : δ ≤ t.re)
    (hb : ∀ n : ℕ, ‖modified E t n‖ ≤ C * (n:ℝ)^(1/2 + δ/2 : ℝ)) (r : ℕ) :
    ‖modified E t (r^2)‖ / (r : ℝ) ^ (2+2*t.re : ℝ) ≤ C * (r : ℝ)^(-1-δ : ℝ) := by
  by_cases hr : r = 0
  · subst r
    rw [show (0:ℕ)^2 = 0 by decide, modified_zero, norm_zero, zero_div]
    positivity
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr1
  calc
    _ ≤ C * ((r^2:ℕ):ℝ)^(1/2+δ/2:ℝ) / (r : ℝ)^(2+2*t.re:ℝ) :=
      div_le_div_of_nonneg_right (hb _) (by positivity)
    _ = C * (r:ℝ)^(((2:ℕ):ℝ) * (1/2+δ/2) - (2+2*t.re) : ℝ) := by
      rw [Nat.cast_pow, mul_div_assoc, Real.rpow_sub hr0, Real.rpow_natCast_mul hr0.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1
      (by push_cast; linarith)) hC.le

private theorem diagonal_majorant (E : ShortCurve) {δ:ℝ} (hδ:0<δ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ t : ℂ, δ ≤ t.re → ∀ r:ℕ,
      ‖modified E t (r^2)‖ / (r:ℝ) ^ (2+2*t.re : ℝ) ≤ u r := by
  obtain ⟨C,hC,hb⟩ := modified_bound E (ε:=δ/2) (by positivity)
  exact ⟨_,(Real.summable_nat_rpow.mpr (show -1-δ < (-1:ℝ) by linarith)).mul_left C,
    fun t ht => square_majorant E hC ht (hb t (by linarith))⟩

theorem summable_diagonal_norm (E : ShortCurve) {t : ℂ} (ht : 0 < t.re) :
    Summable (fun r : ℕ => ‖modified E t (r^2)‖ / (r : ℝ) ^ (2 + 2 * t.re : ℝ)) := by
  obtain ⟨u,hu,hb⟩ := diagonal_majorant E ht
  exact Summable.of_nonneg_of_le (fun _ => by positivity) (hb t le_rfl) hu

private def diagonalTerm (E : ShortCurve) (M r : ℕ) (t : ℂ) : ℂ :=
  if r.Coprime M ∧ r ≠ 0 then
    modified E t (r^2) * (r:ℂ)^(-(2+2*t)) * totFactor (M*r) else 0

private theorem diagonal_term_le (E : ShortCurve) (M r : ℕ) (t : ℂ) :
    ‖diagonalTerm E M r t‖ ≤ ‖modified E t (r^2)‖ / (r:ℝ) ^ (2+2*t.re:ℝ) := by
  unfold diagonalTerm
  split_ifs with h
  · have he : (2 + 2*t).re = 2 + 2*t.re := by simp
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h.2),
      Complex.neg_re, he, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv]
    exact mul_le_of_le_one_right (by positivity) (tot_bound _)
  · rw [norm_zero]
    positivity

theorem summable_diagonal (E : ShortCurve) (M : ℕ) {t : ℂ} (ht : 0 < t.re) :
    Summable (fun r : ℕ => if r.Coprime M ∧ r ≠ 0 then
      modified E t (r^2) * (r:ℂ)^(-(2+2*t)) * totFactor (M*r) else 0) :=
  Summable.of_norm_bounded (summable_diagonal_norm E ht) fun r => diagonal_term_le E M r t

private theorem analytic_term (E : ShortCurve) (M r : ℕ) {t : ℂ} (ht : 0 < t.re) :
    AnalyticAt ℂ (diagonalTerm E M r) t := by
  unfold diagonalTerm
  by_cases hr : r.Coprime M ∧ r ≠ 0
  · have he : AnalyticAt ℂ (fun s : ℂ => -(2 + 2*s)) t :=
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).neg
    have hp : AnalyticAt ℂ (fun s : ℂ => (r:ℂ)^(-(2+2*s))) t :=
      analyticAt_const.cpow he (Complex.natCast_mem_slitPlane.mpr hr.2)
    simp only [ite_eq_left hr]
    exact ((analytic_modified E (r^2) (by linarith : -(1/8) ≤ t.re)).mul hp).mul analyticAt_const
  · simp only [ite_eq_right hr]
    exact analyticAt_const

theorem analytic_diagonalSum (E : ShortCurve) (M : ℕ) :
    AnalyticOnNhd ℂ (diagonalSum E M) {t : ℂ | 0 < t.re} := by
  intro t ht
  change 0 < t.re at ht
  let δ := t.re / 2
  have hδ : 0 < δ := by unfold δ; positivity
  let U := {s : ℂ | δ < s.re}
  have hop : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨u,hu,hb⟩ := diagonal_majorant E hδ
  have hd : DifferentiableOn ℂ (diagonalSum E M) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := diagonalTerm E M)
      hu ?_ hop ?_
    · intro r s hs
      exact (analytic_term E M r (lt_trans hδ hs)).differentiableAt.differentiableWithinAt
    · intro r s hs
      exact (diagonal_term_le E M r s).trans (hb s (le_of_lt hs) r)
  exact hd.analyticOnNhd hop t (show δ < t.re by unfold δ; linarith)

#print axioms summable_diagonal_norm
#print axioms summable_diagonal
#print axioms analytic_diagonalSum

end PrimeTwists.Moment
