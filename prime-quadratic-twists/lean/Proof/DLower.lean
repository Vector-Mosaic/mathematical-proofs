import DLEuler

/-!
# Linear decay of the diagonal would force square summability

The comparison of Euler products bounds the series with the squared
coefficients uniformly as t decreases to zero. We pass to the limit
in each finite sum separately, so convergence at the endpoint is
a conclusion of the proof.
-/

noncomputable section
namespace PrimeTwists.Moment

open Filter Topology Asymptotics

namespace Lower

theorem uniform_bound (E : ShortCurve) (M : ℕ) [NeZero M] (hN : conductor E ∣ M)
    (hbig : ∀ p : ℕ, p.Prime → p ≤ 10000 → p ∣ M) {C t : ℝ} (hC : 0 ≤ C)
    (ht : 0 < t) (ht' : t ≤ 1) (h : ‖diagonalSum E M t‖ ≤ C*t) :
    (∑' n, square E t n) ≤ (∏' p, factor M p) * (2*C) / ‖totFactor M‖ := by
  have htot : 0 < ‖totFactor M‖ := lt_of_lt_of_le (tot_pos M) (Complex.re_le_norm _)
  have hz : (∑' n, zetaTerm t n) * ‖diagonalSum E M t‖ ≤ 2*C := by
    calc
      _ ≤ (1 + 1/(2*t)) * (C*t) :=
        mul_le_mul (zeta_upper ht) h (norm_nonneg _) (by positivity)
      _ = C*t + C/2 := by field_simp
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ht' hC]
  rw [le_div_iff₀ htot]
  calc
    _ ≤ (∏' p, factor M p) * (∑' n, zetaTerm t n) * ‖∑' n, term E M t n‖ *
        ‖totFactor M‖ :=
      mul_le_mul_of_nonneg_right (global_compare E M hN hbig ht) htot.le
    _ = (∏' p, factor M p) * ((∑' n, zetaTerm t n) * ‖diagonalSum E M t‖) := by
      rw [diagonal_factor, norm_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (product_nonneg M)

theorem square_limit (E : ShortCurve) (n : ℕ) :
    Tendsto (fun t : ℝ => square E t n) (𝓝[>] (0 : ℝ))
      (𝓝 (‖(E.model.LFunction n : ℂ)‖^2 / (n:ℝ)^2)) := by
  by_cases hn : n = 0
  · subst n
    simp [square]
  have hc : ContinuousAt (fun t : ℝ => square E t n) 0 := by
    unfold square weight
    fun_prop (disch := positivity)
  have h₀ : square E 0 n = ‖(E.model.LFunction n : ℂ)‖^2 / (n:ℝ)^2 := by
    rw [square, weight, mul_zero, add_zero, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two,
      div_eq_mul_inv]
  rw [← h₀]
  exact hc.continuousWithinAt

end Lower

open Lower

/-- If the modified square sum vanished to first order on the positive real
axis, then the central square-coefficient series would converge. -/
theorem diagonal_contradiction (E : ShortCurve) (M : ℕ) [NeZero M] (hN : conductor E ∣ M)
    (hbig : ∀ p : ℕ, p.Prime → p ≤ 10000 → p ∣ M)
    (h : (fun t : ℝ => diagonalSum E M t) =O[𝓝[>] (0:ℝ)] (fun t : ℝ => t)) :
    Summable (fun n : ℕ => ‖(E.model.LFunction n : ℂ)‖^2 / (n:ℝ)^2) := by
  obtain ⟨C, hC, hO⟩ := h.exists_nonneg
  apply summable_of_sum_le (c := (∏' p, factor M p) * (2*C) / ‖totFactor M‖)
    (fun _ => by positivity)
  intro s
  apply le_of_tendsto (tendsto_finsetSum (f := fun n t => square E t n)
    s (fun n _ => square_limit E n))
  filter_upwards [hO.bound, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht₀ ht₁
  change 0 < t at ht₀
  change t < 1 at ht₁
  change ‖diagonalSum E M t‖ ≤ C * ‖t‖ at ht
  rw [Real.norm_of_nonneg ht₀.le] at ht
  exact ((square_summable E ht₀).sum_le_tsum s (fun n _ => square_nonneg E t n)).trans
    (Lower.uniform_bound E M hN hbig hC ht₀ ht₁.le ht)

#print axioms diagonal_contradiction

end PrimeTwists.Moment
