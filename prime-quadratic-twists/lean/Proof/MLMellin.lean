import PrimeTwists.Modularity

/-!
# A Mellin bound for translated weight-two forms

The pointwise majorant D exp(-y) / y gives both holomorphy and an
explicit integral bound. The factor left after removing D is continuous
on Re(s) > 1. We only take its maximum once, on a fixed compact set.
-/

noncomputable section

namespace PrimeTwists.Moment.PeriodicL

open MeasureTheory Set Asymptotics Filter
open scoped Topology Real

def Envelope (F : ℝ → ℂ) (D : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → ‖F y‖ ≤ D * Real.exp (-y) / y

private theorem differentiable_mellin {F : ℝ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hF : ContinuousOn F (Ioi 0)) (hb : Envelope F D) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (mellin F) s := by
  refine mellin_differentiableAt_of_isBigO_rpow_exp one_pos
    (hF.locallyIntegrableOn measurableSet_Ioi) ?_ ?_ hs
  · apply IsBigO.of_bound D
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    rw [neg_one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (hb y (one_pos.trans_le hy)).trans (div_le_self (by positivity) hy)
  · apply IsBigO.of_bound D
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
    exact (hb y hy).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (by linarith))) hy.le)

private theorem norm_mellin {F : ℝ → ℂ} {D : ℝ}
    (hb : Envelope F D) {s : ℂ} (hs : 1 < s.re) :
    ‖mellin F s‖ ≤ D * Real.Gamma (s.re - 1) := by
  have hs' : 0 < s.re - 1 := sub_pos.mpr hs
  rw [mellin, Real.Gamma_eq_integral hs', ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((Real.GammaIntegral_convergent hs').const_mul D)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.sub_re, Complex.one_re, Real.rpow_sub_one hy.ne' (s.re - 1)]
  calc
    _ ≤ y ^ (s.re - 1) * (D * Real.exp (-y) / y) :=
      mul_le_mul_of_nonneg_left (hb y hy) (by positivity)
    _ = _ := by ring

/-- Remove the archimedean factor of the Mellin transform at frequency 2π. -/
def scale (s : ℂ) : ℂ := ((↑(2 * π : ℝ) : ℂ) ^ s) * (Complex.Gamma s)⁻¹

private theorem differentiable_scale : Differentiable ℂ scale := by
  intro s
  exact (differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr
    Real.two_pi_pos.ne'))).mul (Complex.differentiable_one_div_Gamma s)

def transform (F : ℝ → ℂ) (t : ℂ) : ℂ :=
  scale (3/2 + t) * mellin F (3/2 + t)

theorem analytic_transform {F : ℝ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hF : ContinuousOn F (Ioi 0)) (hb : Envelope F D) :
    AnalyticOnNhd ℂ (transform F) {t | -1/4 < t.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro t (ht : -1/4 < t.re)
  have hs : 1 < (3/2 + t : ℂ).re := by norm_num; linarith
  exact ((differentiable_scale _ |>.mul (differentiable_mellin hD hF hb hs)).comp t
    (differentiableAt_const (3/2 : ℂ) |>.add differentiableAt_id)).differentiableWithinAt

/-- The constant here is independent of the function and its majorant. -/
theorem transform_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ {F : ℝ → ℂ} {D : ℝ}, 0 ≤ D → Envelope F D →
      ∀ t : ℂ, -1/8 ≤ t.re → ‖t‖ ≤ 405 → ‖transform F t‖ ≤ B * D := by
  let S := Metric.closedBall (0 : ℂ) 405 ∩ {t : ℂ | -1/8 ≤ t.re}
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hr (t : ℂ) (ht : t ∈ S) : 1 < (3/2 + t : ℂ).re := by
    have : -1/8 ≤ t.re := ht.2
    norm_num
    linarith
  let g (t : ℂ) := ‖scale (3/2 + t)‖ * Real.Gamma ((3/2 + t : ℂ).re - 1)
  have hg : ContinuousOn g S := by
    intro t ht
    have hΓ : ContinuousAt Real.Gamma ((3/2 + t : ℂ).re - 1) :=
      (Real.differentiableAt_Gamma (fun m => by
        have := hr t ht
        linarith [Nat.cast_nonneg (α := ℝ) m])).continuousAt
    exact (((differentiable_scale.continuous.comp
      (continuous_const.add continuous_id)).norm.continuousAt).mul
        (hΓ.comp (f := fun x : ℂ => (3/2 + x : ℂ).re - 1) (by fun_prop))).continuousWithinAt
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hg
  refine ⟨max 1 B, lt_max_of_lt_left one_pos, ?_⟩
  intro F D hD hb t ht ht'
  have htS : t ∈ S := ⟨by simpa [Metric.mem_closedBall] using ht', ht⟩
  rw [transform, norm_mul]
  calc
    _ ≤ ‖scale (3/2 + t)‖ * (D * Real.Gamma ((3/2 + t : ℂ).re - 1)) :=
      mul_le_mul_of_nonneg_left (norm_mellin hb (hr t htS)) (norm_nonneg _)
    _ = g t * D := by unfold g; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((le_abs_self (g t)).trans ((hB t htS).trans (le_max_right _ _))) hD

/-- Identify the normalized Mellin transform with the original Dirichlet
series on its half-plane of absolute convergence. -/
theorem transform_hasSum {F : ℝ → ℂ} {a : ℕ → ℂ} (ha : a 0 = 0)
    (hF : ∀ y : ℝ, 0 < y → HasSum
      (fun n : ℕ => a n * ↑(Real.exp (-(2 * π * n) * y))) (F y))
    (t : ℂ) (ht : 2 < t.re)
    (hsum : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (3/2 + t : ℂ).re)) :
    LSeriesHasSum a (3/2 + t) (transform F t) := by
  let s : ℂ := 3/2 + t
  have hs : 0 < s.re := by dsimp [s]; norm_num; linarith
  have hsum' : Summable (fun n : ℕ => ‖a n‖ / (2 * π * n) ^ s.re) := by
    simp_rw [mul_comm (2 * π), Real.mul_rpow (Nat.cast_nonneg _) Real.two_pi_pos.le,
      ← div_div]
    exact hsum.div_const _
  have hp (n : ℕ) : a n = 0 ∨ 0 < 2 * π * n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact .inl ha
    · exact .inr (by positivity)
  have hM := (hasSum_mellin hp hs hF hsum').mul_left (scale s)
  rw [LSeriesHasSum, funext (LSeries.term_of_ne_zero' (Complex.ne_zero_of_re_pos hs) _)]
  apply hM.congr_fun
  intro n
  change a n / (n : ℂ) ^ s =
    scale s * (Complex.Gamma s * a n / (↑(2 * π * n : ℝ) : ℂ) ^ s)
  rw [Complex.ofReal_mul, scale, Complex.mul_cpow_ofReal_nonneg Real.two_pi_pos.le
    (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hpow := Complex.cpow_ne_zero_iff (y := s) |>.mpr
    (.inl <| Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hs
  field_simp

#print axioms analytic_transform
#print axioms transform_bound
#print axioms transform_hasSum

end PrimeTwists.Moment.PeriodicL
