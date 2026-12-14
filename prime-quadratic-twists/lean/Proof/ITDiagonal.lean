import ITSeries

/-!
# The first derivative on the diagonal

A locally uniform majorant on the intersection lets us differentiate
three one-variable series. The product rule holds before summing, so the
two partial derivatives add to the derivative along the diagonal.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter Metric Set Asymptotics
open scoped Topology

/-- An analytic function whose value and first derivative vanish at zero
has an analytic quotient by the square of the coordinate. -/
theorem analytic_factor_sq {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ t, f t = t ^ 2 * g t := by
  refine ⟨dslope (dslope f 0) 0, (hf.dslope 0).dslope 0, fun t => ?_⟩
  have h : t * dslope f 0 t = f t := by
    simpa [h₀] using sub_smul_dslope f 0 t
  have h' : t * dslope (dslope f 0) 0 t = dslope f 0 t := by
    simpa [dslope_same, h₁] using sub_smul_dslope (dslope f 0) 0 t
  rw [pow_two, mul_assoc, h', h]

theorem isBigO_sq_of_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h₀ : f 0 = 0) (h₁ : deriv f 0 = 0) :
    f =O[𝓝 0] (fun t => t ^ 2) := by
  obtain ⟨g,hg,he⟩ := analytic_factor_sq hf h₀ h₁
  refine IsBigO.of_bound (‖g 0‖ + 1) ?_
  have hb : ∀ᶠ t in 𝓝 (0 : ℂ), ‖g t‖ < ‖g 0‖ + 1 :=
    hg.continuousAt.norm.eventually_lt continuousAt_const (by simp)
  filter_upwards [hb] with t ht
  rw [he, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)

namespace StripSeries
variable {A R C T : ℝ} {b : ℕ → ℂ → ℂ} (h : StripSeries b A R C)
include h

theorem deriv_diag (T : ℝ) {z : ℂ} (hz : |z.re| < A) (ht : dist z (T : ℂ) < R) :
    deriv (fun w => diskSum b T w w) z =
      deriv (fun w => diskSum b T w z) z + deriv (fun w => diskSum b T z w) z := by
  obtain ⟨r,hzr,hr⟩ := exists_between ht
  let U := {w : ℂ | |w.re| < A} ∩ ball (T : ℂ) r
  have ho : IsOpen U := (isOpen_strip A).inter isOpen_ball
  have hmem : z ∈ U := ⟨hz,hzr⟩
  have hr₀ : 0 ≤ r := dist_nonneg.trans hzr.le
  have hR := h.hR
  have hu : Summable (fun n : ℕ => C * (R⁻¹) ^ n * r ^ n) := by
    simp_rw [mul_assoc, ← mul_pow, ← div_eq_inv_mul]
    exact (summable_geometric_of_lt_one (div_nonneg hr₀ hR.le)
      ((div_lt_one hR).mpr hr)).mul_left C
  let p (n : ℕ) (w : ℂ) := (w - (T : ℂ)) ^ n
  have hp (n : ℕ) : Differentiable ℂ (p n) := (differentiable_id.sub_const _).pow n
  have bound (n : ℕ) (w : ℂ) (hw : w ∈ U) (x : ℂ) (hx : |x.re| ≤ A) :
      ‖b n x * p n w‖ ≤ C * (R⁻¹) ^ n * r ^ n := by
    rw [norm_mul, show p n w = (w - (T : ℂ)) ^ n from rfl, norm_pow, ← dist_eq_norm]
    have ha := h.bound n hx
    exact mul_le_mul ha (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hw.2).le n)
      (by positivity) ((norm_nonneg _).trans ha)
  have hdiag := hasSum_deriv_of_summable_norm (F := fun n w => b n w * p n w)
    hu (fun n => ((h.diff n).mono inter_subset_left).mul (hp n).differentiableOn) ho
    (fun n w hw => bound n w hw w (le_of_lt hw.1)) hmem
  have hright := hasSum_deriv_of_summable_norm (F := fun n w => b n z * p n w)
    hu (fun n => (hp n).differentiableOn.const_mul _) ho
    (fun n w hw => bound n w hw z hz.le) hmem
  have hd (n : ℕ) :
      deriv (fun w => b n w * p n w) z =
        deriv (b n) z * p n z + deriv (fun w => b n z * p n w) z := by
    rw [deriv_const_mul _ (hp n z)]
    exact deriv_mul ((h.diff n).differentiableAt ((isOpen_strip A).mem_nhds hz)) (hp n z)
  simp_rw [hd] at hdiag
  exact hdiag.unique ((h.hasSum_deriv T hz ht).add hright)

theorem diag_isBigO (hT : |T| < R)
    (h₀ : diskSum b T 0 0 = 0) (h₁ : deriv (fun t => diskSum b T 0 t) 0 = 0)
    (h₂ : deriv (fun z => diskSum b T z 0) 0 = 0) :
    (fun t => diskSum b T t t) =O[𝓝 0] (fun t => t ^ 2) := by
  have hz : |(0 : ℂ).re| < A := by simpa using h.hA
  have ht : dist (0 : ℂ) (T : ℂ) < R := by simpa using hT
  refine isBigO_sq_of_analytic ((h.diff_diag T).analyticAt
    (((isOpen_strip A).inter isOpen_ball).mem_nhds ⟨hz,ht⟩)) h₀ ?_
  rw [h.deriv_diag T hz ht, h₁, h₂, zero_add]


/-- Continue the two identities known as germs at the centre to the full
disk. Only the value at zero of the second continued identity is needed. -/
theorem diag_isBigO_of_factor (hT : |T| < R) {Q V : ℂ → ℂ}
    (hQ : AnalyticOnNhd ℂ Q (ball (T : ℂ) R))
    (hV : AnalyticOnNhd ℂ V (ball (T : ℂ) R))
    (hq : diskSum b T 0 =ᶠ[𝓝 (T : ℂ)] fun t => t ^ 2 * Q t)
    (hv : (fun t => deriv (fun z => diskSum b T z t) 0) =ᶠ[𝓝 (T : ℂ)]
      fun t => t ^ 2 * V t) :
    (fun t => diskSum b T t t) =O[𝓝 0] (fun t => t ^ 2) := by
  have hc := (convex_ball (T : ℂ) R).isPreconnected
  have ht : (0 : ℂ) ∈ ball (T : ℂ) R := by simpa [mem_ball] using hT
  have hm := mem_ball_self (x := (T : ℂ)) h.hR
  have hsq : AnalyticOnNhd ℂ (fun t : ℂ => t ^ 2) (ball (T : ℂ) R) :=
    fun _ _ => analyticAt_id.pow 2
  have hz : |(0 : ℂ).re| ≤ A := by simpa using h.hA.le
  have he := ((h.diff_right T hz).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hsq.mul hQ) hc hm hq
  have he' := (h.analytic_deriv_zero T).eqOn_of_preconnected_of_eventuallyEq
    (hsq.mul hV) hc hm hv
  apply h.diag_isBigO hT
  · simpa using he ht
  · have he0 : diskSum b T 0 =ᶠ[𝓝 (0 : ℂ)] fun t => t ^ 2 * Q t :=
      (eventually_mem_set.mpr (isOpen_ball.mem_nhds ht)).mono fun _ hx => he hx
    have hd := (hasDerivAt_pow 2 (0 : ℂ)).mul (hQ 0 ht).differentiableAt.hasDerivAt
    simpa using (hd.congr_of_eventuallyEq he0).deriv
  · simpa using he' ht

/-- The allowed rightward displacement of the centre keeps this entire
open disk in the half-plane of analyticity. Equality is allowed at the
leftmost boundary point of the disk. -/
theorem diag_isBigO_of_halfPlane (hT₀ : 0 < T) (hT : T < R) (hR : R ≤ T + 1/8)
    {Q V : ℂ → ℂ}
    (hQ : AnalyticOnNhd ℂ Q {t : ℂ | -(1/8) < t.re})
    (hV : AnalyticOnNhd ℂ V {t : ℂ | -(1/8) < t.re})
    (hq : diskSum b T 0 =ᶠ[𝓝 (T : ℂ)] fun t => t ^ 2 * Q t)
    (hv : (fun t => deriv (fun z => diskSum b T z t) 0) =ᶠ[𝓝 (T : ℂ)]
      fun t => t ^ 2 * V t) :
    (fun t => diskSum b T t t) =O[𝓝 0] (fun t => t ^ 2) := by
  have hs : ball (T : ℂ) R ⊆ {t : ℂ | -(1/8) < t.re} := by
    intro t ht
    have hdist := mem_ball.mp ht
    rw [dist_eq_norm] at hdist
    have hl := (abs_lt.mp ((abs_re_le_norm _).trans_lt hdist)).1
    rw [sub_re, ofReal_re] at hl
    change -(1/8) < t.re
    linarith
  exact h.diag_isBigO_of_factor ((abs_of_pos hT₀).trans_lt hT)
    (fun x hx => hQ x (hs hx)) (fun x hx => hV x (hs hx)) hq hv

#print axioms diag_isBigO_of_factor
#print axioms diag_isBigO_of_halfPlane

#print axioms analytic_factor_sq
#print axioms isBigO_sq_of_analytic
#print axioms deriv_diag
#print axioms diag_isBigO

end StripSeries
end PrimeTwists.Moment
