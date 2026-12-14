import MFAnalytic
import ITDiagonal

/-!
# A double zero on the central diagonal

At z = 0 both the value and the first derivative of the kernel sum
come from the untwisted term. Its two coefficients extend in the
variable t throughout the required half-plane, and the common
prefactor contributes t² to both identities.
-/

noncomputable section
namespace PrimeTwists.Moment
open Filter Metric Asymptotics
open scoped Classical Topology

variable {E : ShortCurve} {M : ℕ} [NeZero M] {ε : ℤˣ} {G : ℕ → ℂ → ℂ} {t : ℂ}

private theorem even_derivative {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0)
    (he : ∀ x, f (-x) = f x) : HasDerivAt f 0 0 := by
  have hd := hf.hasDerivAt
  have h := hd.comp_of_eq (0:ℂ) (hasDerivAt_id' (0:ℂ)).fun_neg (neg_zero.symm)
  rw [show f ∘ (fun x => -x) = f from funext he] at h
  apply hd.congr_deriv
  linear_combination hd.unique h / 2

private theorem central_region (ht : t ∈ ball (100:ℂ) 1) : -(1/8) < t.re := by
  have h := (Complex.abs_re_le_norm (t-100)).trans_lt
    (show ‖t-100‖ < 1 by rwa [← dist_eq_norm])
  norm_num at h
  linarith [(abs_lt.mp h).1]

private theorem central_factor_region (ht : -(1/8) < t.re) :
    |(0:ℂ).re| < 1/2 + t.re := by
  simp only [Complex.zero_re, abs_zero]
  linarith

/-- The z derivative only sees the derivative of the completed twist. -/
private theorem summand_derivative (hG : Completions E M ε G)
    (ht : -(1/8) < t.re) (k : ℕ) :
    deriv (fun z => firstSummand E M G z t k) 0 =
      if active M k then weight M k * (k:ℂ)^(-(1+t)) * deriv (G k) 0 *
        symProduct E M k 0 t else 0 := by
  by_cases hk : active M k
  · have hsym := even_derivative (analytic_symProduct_left E M k
      (symRegion_small (by norm_num : |(0:ℂ).re| ≤ 1/16) ht)).differentiableAt
        (fun z => symProduct_neg E M k z t)
    have hg := (hG.entire k hk 0 (Set.mem_univ _)).differentiableAt.hasDerivAt
    have h := (hg.const_mul (weight M k * (k:ℂ)^(-(1+t)))).fun_mul hsym
    simpa only [firstSummand, ite_eq_left hk, mul_zero, add_zero] using h.deriv
  · simp [firstSummand, hk]

private def lone (E : ShortCurve) (M : ℕ) [NeZero M] (a t : ℂ) :=
  if active M 1 then weight M 1 * a * symProduct E M 1 0 t else 0

private theorem lone_analytic (E : ShortCurve) (M : ℕ) [NeZero M] (a : ℂ) :
    AnalyticOnNhd ℂ (fun t => firstFactor E M 0 t * lone E M a t)
      {t : ℂ | -(1/8) < t.re} := by
  intro t ht
  apply (analytic_firstFactor_right E M (central_factor_region ht)).mul
  change AnalyticAt ℂ (fun z => lone E M a z) t
  by_cases hk : active M 1
  · simp only [lone, ite_eq_left hk]
    exact analyticAt_const.mul (analytic_symProduct_right E M 1
      (symRegion_small (by norm_num) ht))
  · simp only [lone, ite_eq_right hk]
    exact analyticAt_const

variable (hh : ∀ k, active M k → k ≠ 1 → G k 0 = 0 ∧ deriv (G k) 0 = 0)
include hh

private theorem central_value (E : ShortCurve) (t : ℂ) :
    firstSide E M G 0 t = t^2 * (firstFactor E M 0 t * lone E M (G 1 0) t) := by
  have hz (k : ℕ) (hk : k ≠ 1) : firstSummand E M G 0 t k = 0 := by
    by_cases ha : active M k
    · simp [firstSummand, ha, (hh k ha hk).1]
    · simp [firstSummand, ha]
  rw [firstSide, tsum_eq_single 1 hz]
  simp [firstSummand, lone, mul_assoc]

private theorem central_deriv (hG : Completions E M ε G)
    (ht : t ∈ ball (100:ℂ) 1) :
    deriv (fun z => firstSide E M G z t) 0 =
      t^2 * (firstFactor E M 0 t * lone E M (deriv (G 1) 0) t) := by
  have hr := central_region ht
  have hz (k : ℕ) (hk : k ≠ 1) :
      deriv (fun z => firstSummand E M G z t k) 0 = 0 := by
    rw [summand_derivative hG hr]
    by_cases ha : active M k
    · simp [ha, (hh k ha hk).2]
    · simp [ha]
  have hsum : deriv (fun z => ∑' k, firstSummand E M G z t k) 0 =
      lone E M (deriv (G 1) 0) t := by
    rw [← (first_hasSum_deriv hG ht).tsum_eq, tsum_eq_single 1 hz, summand_derivative hG hr]
    simp [lone]
  have hfac := even_derivative
    (analytic_firstFactor_left E M (central_factor_region hr)).differentiableAt
    (fun z => firstFactor_neg E M z t)
  have hsq : HasDerivAt (fun z : ℂ => t^2-z^2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℂ)).const_sub (t^2)
  have hd := (hsq.fun_mul hfac).fun_mul (first_sum_diff hG ht).hasDerivAt
  simpa only [firstSide, hsum, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, add_zero, zero_add, mul_assoc] using hd.deriv

omit hh in
/-- The two continued identities force the diagonal to vanish to order
at least two under simultaneous central vanishing at all active k ≠ 1. -/
theorem central_diagonal (hG : Completions E M ε G)
    (hh : ∀ k, active M k → k ≠ 1 → G k 0 = 0 ∧ deriv (G k) 0 = 0)
    {b : ℕ → ℂ → ℂ} {C : ℝ} (hs : StripSeries b 12 (100+1/16) C)
    (hid : ∀ z : ℂ, |z.re| ≤ 12 → ∀ t ∈ ball (100:ℂ) 1,
      firstSide E M G z t = diskSum b 100 z t) :
    (fun t : ℂ => diskSum b 100 t t) =O[𝓝 0] (fun t : ℂ => t^2) := by
  apply hs.diag_isBigO_of_halfPlane (by norm_num) (by norm_num) (by norm_num)
    (lone_analytic E M (G 1 0)) (lone_analytic E M (deriv (G 1) 0))
  · rw [Complex.ofReal_ofNat]
    filter_upwards [ball_mem_nhds (100:ℂ) zero_lt_one] with t ht
    exact (hid 0 (by norm_num) t ht).symm.trans (central_value hh E t)
  · rw [Complex.ofReal_ofNat]
    filter_upwards [ball_mem_nhds (100:ℂ) zero_lt_one] with t ht
    have hz : ∀ᶠ z : ℂ in 𝓝 0, |z.re| < 12 :=
      Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds (by norm_num))
    have he : (fun z => diskSum b 100 z t) =ᶠ[𝓝 0] (fun z => firstSide E M G z t) :=
      hz.mono fun z h => (hid z h.le t ht).symm
    exact he.deriv_eq.trans (central_deriv hh hG ht)

#print axioms central_diagonal

end PrimeTwists.Moment
