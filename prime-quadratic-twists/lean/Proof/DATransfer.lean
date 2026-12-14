import DAAnalytic
import MWFactors
import DLower
import TVDivergence
import ITSeries

/-!
# Transfer the diagonal to the positive real axis

The overlap between the strip, the disk and the open right half-plane
is convex. We continue the diagonal identity there and divide out one
linear factor and a scalar nonzero at the origin. Quadratic decay on
the disk would then force convergence of the weight-two second moment.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter Metric Set Asymptotics
open scoped Topology

/-- The scalar remaining after extracting the explicit factor t. -/
def diagonalScalar (E : ShortCurve) (M : ℕ) (t : ℂ) : ℂ :=
  2 * Complex.exp (t^2) * arch E t * omitEuler E M (-t) * zetaAway M (2+4*t)

theorem diagonal_eq (E : ShortCurve) (M : ℕ) (t : ℂ) :
    diagonal E M t = t * diagonalScalar E M t * diagonalSum E M t := by
  unfold diagonal diagonalScalar
  ring

private theorem diagonal_zeta_re {t : ℂ} (ht : 0 ≤ t.re) : 1 < (2 + 4*t).re := by
  rw [Complex.add_re, Complex.mul_re]
  norm_num
  linarith

private theorem analytic_exponential {t : ℂ} :
    AnalyticAt ℂ (fun z : ℂ => 2 * Complex.exp (z^2)) t := by
  exact analyticAt_const.mul (analyticAt_id.pow 2).cexp

private theorem analytic_removed (E : ShortCurve) (M : ℕ) (t : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => omitEuler E M (-z)) t :=
  (analytic_omitEuler E M (-t)).comp analyticAt_id.neg

private theorem analytic_shifted_zeta (M : ℕ) [NeZero M] {t : ℂ}
    (ht : 0 ≤ t.re) : AnalyticAt ℂ (fun z : ℂ => zetaAway M (2+4*z)) t := by
  change AnalyticAt ℂ (zetaAway M ∘ (fun z : ℂ => 2+4*z)) t
  refine AnalyticAt.comp ?_ ?_
  · exact analytic_zetaAway M (diagonal_zeta_re ht)
  · fun_prop

theorem analytic_diagonalScalar (E : ShortCurve) (M : ℕ) [NeZero M] {t : ℂ}
    (ht : 0 ≤ t.re) : AnalyticAt ℂ (diagonalScalar E M) t := by
  unfold diagonalScalar
  have ha := analytic_arch E (show -1 < t.re by linarith)
  exact ((analytic_exponential.mul ha).mul (analytic_removed E M t)).mul
    (analytic_shifted_zeta M ht)

theorem diagonalScalar_ne_zero (E : ShortCurve) (M : ℕ) : diagonalScalar E M 0 ≠ 0 := by
  simp [diagonalScalar, arch_zero, omitEuler_ne_zero, zetaAway_two_ne_zero]

theorem analytic_diagonal (E : ShortCurve) (M : ℕ) [NeZero M] :
    AnalyticOnNhd ℂ (diagonal E M) {t : ℂ | 0 < t.re} := by
  rw [funext (diagonal_eq E M)]
  intro t ht
  exact (analyticAt_id.mul (analytic_diagonalScalar E M (le_of_lt ht))).mul
    (analytic_diagonalSum E M t ht)

theorem diagonalScalar_lower (E : ShortCurve) (M : ℕ) [NeZero M] :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℂ in 𝓝 0, c ≤ ‖diagonalScalar E M t‖ := by
  have hp := norm_pos_iff.mpr (diagonalScalar_ne_zero E M)
  have hh := (analytic_diagonalScalar E M (t := 0) (by simp)).continuousAt.norm
  exact ⟨_, half_pos hp, (hh.eventually (lt_mem_nhds (half_lt_self hp))).mono
    (fun _ h => h.le)⟩

private theorem tendsto_ofReal_right :
    Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (0 : ℂ)) := by
  simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

/-- Continue the identity from a neighborhood of 11 to the full connected overlap. -/
theorem diagonal_continue (E : ShortCurve) (M : ℕ) [NeZero M]
    {b : ℕ → ℂ → ℂ} {C : ℝ} (hs : StripSeries b 12 (100+1/16) C)
    (he : ∀ t : ℂ, 10 < t.re → t.re < 12 → dist t (100:ℂ) < (100+1/16:ℝ) →
      diskSum b 100 t t = diagonal E M t) :
    ∀ t : ℂ, 0 < t.re → t.re < 12 → dist t (100:ℂ) < (100+1/16:ℝ) →
      diskSum b 100 t t = diagonal E M t := by
  let B := ball (100:ℂ) (100+1/16)
  let U := ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z.re < 12}) ∩ B
  have hU : Convex ℝ U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 12)).inter (convex_ball ..)
  have hD : AnalyticOnNhd ℂ (fun t => diskSum b 100 t t) U := by
    have ha := (hs.diff_diag 100).analyticOnNhd ((isOpen_strip 12).inter isOpen_ball)
    intro z hz
    apply ha z
    have hp : 0 < z.re := hz.1.1
    exact ⟨(abs_of_pos hp).trans_lt hz.1.2, by simpa only [ofReal_ofNat] using hz.2⟩
  have hE : AnalyticOnNhd ℂ (diagonal E M) U :=
    fun z hz => analytic_diagonal E M z hz.1.1
  have hB : (11:ℂ) ∈ B := by
    rw [show B = ball (100:ℂ) (100+1/16) from rfl, mem_ball, dist_eq_norm,
      show (11:ℂ)-100 = -89 by norm_num, norm_neg, Complex.norm_ofNat]
    norm_num
  have h11 : (11:ℂ) ∈ U := ⟨⟨by norm_num, by norm_num⟩, hB⟩
  have hne : (fun t => diskSum b 100 t t) =ᶠ[𝓝 (11:ℂ)] diagonal E M := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds
      (by norm_num : 10 < (11:ℂ).re)), continuous_re.continuousAt.eventually
      (gt_mem_nhds (by norm_num : (11:ℂ).re < 12)), isOpen_ball.mem_nhds hB] with t ht hu hd
    exact he t ht hu hd
  intro t ht hu hd
  exact hD.eqOn_of_preconnected_of_eventuallyEq hE hU.isPreconnected h11 hne
    (show t ∈ U from ⟨⟨ht,hu⟩,hd⟩)

/-- Cancel the scalar and one factor of the parameter away from zero. -/
theorem diagonal_decay (E : ShortCurve) (M : ℕ) [NeZero M]
    {d : ℂ → ℂ} (he : ∀ᶠ t : ℝ in 𝓝[>] 0, d t = diagonal E M t)
    (ho : d =O[𝓝 0] (fun t : ℂ => t^2)) :
    (fun t : ℝ => diagonalSum E M t) =O[𝓝[>] (0:ℝ)] (fun t : ℝ => t) := by
  obtain ⟨c,hc,hlo⟩ := diagonalScalar_lower E M
  obtain ⟨C,_,hO⟩ := ho.exists_nonneg
  apply IsBigO.of_bound (C/c)
  filter_upwards [he, tendsto_ofReal_right.eventually hlo, tendsto_ofReal_right.eventually hO.bound,
    self_mem_nhdsWithin] with t he' hlow hb ht
  change 0 < t at ht
  change ‖d t‖ ≤ C * ‖(t:ℂ)^2‖ at hb
  rw [he', diagonal_eq, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg ht.le] at hb
  rw [Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, le_div_iff₀ hc]
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = t * c * ‖diagonalSum E M t‖ := by ring
    _ ≤ t * ‖diagonalScalar E M t‖ * ‖diagonalSum E M t‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow ht.le) (norm_nonneg _)
    _ ≤ C * t^2 := hb
    _ = _ := by ring

/-- Quadratic decay on the disk contradicts the divergence of the squared
Fourier coefficients of the modular form attached to E. -/
theorem diagonal_impossible {w : ShortCurve → ℤˣ}
    (hmod : ModularInput conductor w) (E : ShortCurve) (M : ℕ) [NeZero M]
    (hN : conductor E ∣ M) (hbig : ∀ p : ℕ, p.Prime → p ≤ 10000 → p ∣ M)
    {b : ℕ → ℂ → ℂ} {C : ℝ} (hs : StripSeries b 12 (100+1/16) C)
    (he : ∀ t : ℂ, 10 < t.re → t.re < 12 → dist t (100:ℂ) < (100+1/16:ℝ) →
      diskSum b 100 t t = diagonal E M t)
    (ho : (fun t : ℂ => diskSum b 100 t t) =O[𝓝 0] (fun t : ℂ => t^2)) : False := by
  have hzero : (0 : ℂ) ∈ ball (100:ℂ) (100+1/16) := by norm_num [mem_ball]
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, diskSum b 100 t t = diagonal E M t := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 12)), tendsto_ofReal_right.eventually
      (eventually_mem_set.mpr (isOpen_ball.mem_nhds hzero))] with t ht hu hd
    exact diagonal_continue E M hs he t ht hu hd
  have hsum := diagonal_contradiction E M hN hbig (diagonal_decay E M hnear ho)
  obtain ⟨_,f,_,hq,_⟩ := hmod E
  have hf : f ≠ 0 := by
    intro h
    have h1 := qExpansion_coeff_one_of_modular_coefficients f E hq
    simp [h, UpperHalfPlane.qExpansion_zero] at h1
  apply qExpansion_diverges f hf
  refine hsum.congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · rw [hq n hn]

#print axioms analytic_diagonal
#print axioms diagonalScalar_lower
#print axioms diagonal_continue
#print axioms diagonal_decay
#print axioms diagonal_impossible

end PrimeTwists.Moment
