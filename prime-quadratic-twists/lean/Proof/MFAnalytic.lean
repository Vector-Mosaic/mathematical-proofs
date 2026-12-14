import MSProduct
import MWFactors
import MNWeight
import MSetup

/-!
# The squarefree-kernel side in the initial strip

The decay in the discriminant dominates the uniform twist bound on the
entire closed strip. We use the same majorant for differentiation in the
open strip, continuity on the edges and termwise differentiation at zero.
-/

noncomputable section
namespace PrimeTwists.Moment
open Metric
open scoped Classical

variable {E : ShortCurve} {M : ℕ} [NeZero M] {ε : ℤˣ} {G : ℕ → ℂ → ℂ}
  {z t : ℂ}

private theorem highT (ht : t ∈ ball (100 : ℂ) 1) : 70 < t.re := by
  have h := (Complex.abs_re_le_norm (t-100)).trans_lt
    (show ‖t-100‖ < 1 by rwa [← dist_eq_norm])
  norm_num at h
  linarith [(abs_lt.mp h).1]

private theorem stripOpen : IsOpen {z : ℂ | |z.re| < 12} :=
  isOpen_lt Complex.continuous_re.abs continuous_const

theorem analytic_firstSummand_left (hG : Completions E M ε G) (b : ℕ)
    (h : SymRegion z t) :
    AnalyticAt ℂ (fun x => firstSummand E M G x t b) z := by
  by_cases hb : active M b
  · simp only [firstSummand, ite_eq_left hb]
    exact (analyticAt_const.mul (hG.entire b hb z (Set.mem_univ _))).mul
      (analytic_symProduct_left E M b h)
  · simp only [firstSummand, ite_eq_right hb]
    exact analyticAt_const

theorem analytic_firstSummand_right (_hG : Completions E M ε G) (b : ℕ)
    (h : SymRegion z t) :
    AnalyticAt ℂ (fun x => firstSummand E M G z x b) t := by
  by_cases hb : active M b
  · simp only [firstSummand, ite_eq_left hb]
    have hp : AnalyticAt ℂ (fun x : ℂ => (b:ℂ)^(-(1+x))) t :=
      analyticAt_const.cpow (analyticAt_const.add analyticAt_id).neg
        (Complex.natCast_mem_slitPlane.mpr hb.1.ne_zero)
    exact ((analyticAt_const.mul hp).mul analyticAt_const).mul
      (analytic_symProduct_right E M b h)
  · simp only [firstSummand, ite_eq_right hb]
    exact analyticAt_const

private theorem kernel_majorant (hG : Completions E M ε G) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (z t : ℂ), |z.re| ≤ 12 → 70 < t.re →
      ∀ b : ℕ, ‖firstSummand E M G z t b‖ ≤ u b := by
  obtain ⟨C,hC,hb⟩ := hG.uniform
  obtain ⟨D,hD,hd⟩ := symProduct_bound E
  let A := (Fintype.card (ZMod M)ˣ : ℝ)
  have ha : 0 ≤ A := Nat.cast_nonneg _
  refine ⟨_,(Real.summable_nat_rpow.mpr
    (show (-31:ℝ) < -1 by norm_num)).mul_left (A*C*D), ?_⟩
  intro z t hz ht b
  simp only [firstSummand]
  split
  next h =>
    have h₁ : (1:ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h.1.ne_zero
    have h₀ : (0:ℝ) < b := zero_lt_one.trans_le h₁
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero h.1.ne_zero)]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (weight_bound M b)
      (by positivity)) (hb b h z hz) (by positivity) (by positivity))
      (hd M b z t (symRegion_large hz ht)) (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ = A*C*D * ((b : ℝ) ^ ((-(1+t)).re + ((40 : ℕ) : ℝ))) := by
        rw [Real.rpow_add h₀, Real.rpow_natCast]
        unfold A
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h₁
        (by norm_num; linarith)) (by positivity)
  next =>
    rw [norm_zero]
    positivity

theorem summable_first (hG : Completions E M ε G) (hz : |z.re| ≤ 12) (ht : 70 < t.re) :
    Summable (firstSummand E M G z t) := by
  obtain ⟨u,hu,hb⟩ := kernel_majorant hG
  exact Summable.of_norm_bounded hu (hb z t hz ht)

private theorem summand_diff (hG : Completions E M ε G) (ht : 70 < t.re) (b : ℕ) :
    DifferentiableOn ℂ (fun z => firstSummand E M G z t b) {z | |z.re| < 12} :=
  fun _ hz => (analytic_firstSummand_left hG b
    (symRegion_large (le_of_lt hz) ht)).differentiableAt.differentiableWithinAt

private theorem sum_left (hG : Completions E M ε G) (ht : 70 < t.re) :
    DifferentiableOn ℂ (fun z => ∑' b, firstSummand E M G z t b) {z | |z.re| < 12} := by
  obtain ⟨u,hu,hb⟩ := kernel_majorant hG
  exact Complex.differentiableOn_tsum_of_summable_norm
    (F := fun b z => firstSummand E M G z t b) hu (summand_diff hG ht) stripOpen
    (fun b z hz => hb z t (le_of_lt hz) ht b)

private theorem sum_closed (hG : Completions E M ε G) (ht : 70 < t.re) :
    ContinuousOn (fun z => ∑' b, firstSummand E M G z t b) {z | |z.re| ≤ 12} := by
  obtain ⟨u,hu,hb⟩ := kernel_majorant hG
  exact continuousOn_tsum (f := fun b z => firstSummand E M G z t b)
    (fun b _ hz => (analytic_firstSummand_left hG b
      (symRegion_large hz ht)).continuousAt.continuousWithinAt)
    hu (fun b z hz => hb z t hz ht b)

private theorem sum_right (hG : Completions E M ε G) (hz : |z.re| ≤ 12) :
    AnalyticOnNhd ℂ (fun t => ∑' b, firstSummand E M G z t b) (ball (100:ℂ) 1) := by
  obtain ⟨u,hu,hb⟩ := kernel_majorant hG
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F := fun b t => firstSummand E M G z t b) hu
    (fun b _ ht => (analytic_firstSummand_right hG b
      (symRegion_large hz (highT ht))).differentiableAt.differentiableWithinAt)
    isOpen_ball (fun b t ht => hb z t hz (highT ht) b)).analyticOnNhd isOpen_ball

theorem first_hasSum_deriv (hG : Completions E M ε G) (ht : t ∈ ball (100:ℂ) 1) :
    HasSum (fun b => deriv (fun z => firstSummand E M G z t b) 0)
      (deriv (fun z => ∑' b, firstSummand E M G z t b) 0) := by
  obtain ⟨u,hu,hb⟩ := kernel_majorant hG
  exact Complex.hasSum_deriv_of_summable_norm
    (F := fun b z => firstSummand E M G z t b) hu (summand_diff hG (highT ht)) stripOpen
    (fun b z hz => hb z t (le_of_lt hz) (highT ht) b) (by norm_num)

theorem first_sum_diff (hG : Completions E M ε G) (ht : t ∈ ball (100:ℂ) 1) :
    DifferentiableAt ℂ (fun z => ∑' b, firstSummand E M G z t b) 0 :=
  (sum_left hG (highT ht)).differentiableAt (stripOpen.mem_nhds (by norm_num))

/-! The even factor and the decay that controls the vertical direction. -/

private theorem analytic_factor_comp (E : ShortCurve) (M : ℕ) [NeZero M]
    {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : |(f x).re| < 1/2 + (g x).re) :
    AnalyticAt ℂ (fun u => firstFactor E M (f u) (g u)) x := by
  have h₁ : 1 < (2+2*g x+2*f x).re := by
    simp
    linarith [(abs_lt.mp h).1]
  have h₂ : 1 < (2+2*g x-2*f x).re := by
    simp
    linarith [(abs_lt.mp h).2]
  have h₃ : AnalyticAt ℂ (fun u => 2+2*g u+2*f u) x :=
    (analyticAt_const.add (analyticAt_const.mul hg)).add (analyticAt_const.mul hf)
  have h₄ : AnalyticAt ℂ (fun u => 2+2*g u-2*f u) x :=
    (analyticAt_const.add (analyticAt_const.mul hg)).sub (analyticAt_const.mul hf)
  have h₅ := (analytic_zetaAway M h₁).comp_of_eq h₃ rfl
  have h₆ := (analytic_zetaAway M h₂).comp_of_eq h₄ rfl
  have h₇ := (analytic_omitEuler E M _).comp hf
  have h₈ := (analytic_omitEuler E M _).comp hf.neg
  exact (((((hf.pow 2).cexp).mul h₇).mul h₈).mul h₅).mul h₆

theorem analytic_firstFactor_left (E : ShortCurve) (M : ℕ) [NeZero M]
    (h : |z.re| < 1/2 + t.re) :
    AnalyticAt ℂ (fun u => firstFactor E M u t) z :=
  analytic_factor_comp E M analyticAt_id analyticAt_const h

theorem analytic_firstFactor_right (E : ShortCurve) (M : ℕ) [NeZero M]
    (h : |z.re| < 1/2 + t.re) : AnalyticAt ℂ (firstFactor E M z) t :=
  analytic_factor_comp E M analyticAt_const analyticAt_id h

private theorem gaussian_bound (hz : |z.re| ≤ 12) (ht : t ∈ ball (100:ℂ) 1) :
    ‖(t^2-z^2) * Complex.exp (z^2)‖ ≤ 10345 * Real.exp 144 := by
  have ht₁ : ‖t‖ ≤ 101 := by
    have h := norm_le_insert' t 100
    rw [Complex.norm_ofNat] at h
    have h' : ‖t-100‖ < 1 := by rwa [← dist_eq_norm]
    linarith
  have ht₂ : ‖t‖^2 ≤ (101:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) ht₁ _
  have hz₂ : z.re^2 ≤ (12:ℝ)^2 := sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
  have h₁ : ‖t^2-z^2‖ ≤ 10345 * Real.exp (z.im^2) := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow, norm_pow]
    nlinarith only [ht₂,hz₂,Complex.sq_norm_sub_sq_re z,Real.add_one_le_exp (z.im^2),
      sq_nonneg z.im]
  have h₂ : (z^2).re = z.re^2-z.im^2 := by simp only [sq, Complex.mul_re]
  rw [norm_mul, Complex.norm_exp, h₂]
  refine (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private theorem first_uniform (hG : Completions E M ε G) :
    ∃ B : ℝ, ∀ z : ℂ, |z.re| ≤ 12 → ∀ t ∈ ball (100:ℂ) 1, ‖firstSide E M G z t‖ ≤ B := by
  obtain ⟨C,hC,hc⟩ := omitEuler_bound E M
  obtain ⟨D,hD,hd⟩ := zetaAway_bound M
  obtain ⟨u,hu,hb⟩ := kernel_majorant hG
  refine ⟨10345 * Real.exp 144 * C * C * D * D * (∑' b, u b), ?_⟩
  intro z hz t ht
  have ht' := highT ht
  have hz' : |(-z).re| ≤ 12 := by simpa using hz
  have h₁ : 2 ≤ (2+2*t+2*z).re := by simp; linarith [(abs_le.mp hz).1]
  have h₂ : 2 ≤ (2+2*t-2*z).re := by simp; linarith [(abs_le.mp hz).2]
  have h₃ := (summable_first hG hz ht').hasSum.norm_le_of_bounded hu.hasSum (hb z t hz ht')
  rw [firstSide, firstFactor, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (gaussian_bound hz ht)
    (hc z hz) (norm_nonneg _) (by positivity)) (hc (-z) hz') (norm_nonneg _)
    (by positivity)) (hd _ h₁) (norm_nonneg _) (by positivity)) (hd _ h₂)
    (norm_nonneg _) (by positivity)) h₃ (norm_nonneg _) (by positivity)

theorem firstFactor_neg (E : ShortCurve) (M : ℕ) (z t : ℂ) :
    firstFactor E M (-z) t = firstFactor E M z t := by
  simp only [firstFactor, neg_neg, neg_sq, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem firstSide_reflect (hG : Completions E M ε G) (z t : ℂ) :
    firstSide E M G z t = ((ε : ℤ) : ℂ) * firstSide E M G (-z) t := by
  have hs : (∑' b, firstSummand E M G z t b) =
      ((ε : ℤ) : ℂ) * (∑' b, firstSummand E M G (-z) t b) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro b
    by_cases h : active M b
    · simp only [firstSummand, ite_eq_left h, symProduct_neg]
      rw [hG.reflect b h z]
      ring
    · simp [firstSummand, h]
  rw [firstSide, firstSide, neg_sq, firstFactor_neg, hs]
  ring

/-- The exact five hypotheses for the initial disk of strip interpolation. -/
theorem firstSide_strip (hG : Completions E M ε G) :
    (∀ t ∈ ball (100:ℂ) 1,
      DifferentiableOn ℂ (fun z => firstSide E M G z t) {z | |z.re| < 12}) ∧
    (∀ t ∈ ball (100:ℂ) 1,
      ContinuousOn (fun z => firstSide E M G z t) {z | |z.re| ≤ 12}) ∧
    (∀ z : ℂ, |z.re| ≤ 12 → AnalyticOnNhd ℂ (firstSide E M G z) (ball (100:ℂ) 1)) ∧
    (∃ B : ℝ, ∀ z : ℂ, |z.re| ≤ 12 → ∀ t ∈ ball (100:ℂ) 1, ‖firstSide E M G z t‖ ≤ B) ∧
    (∀ z : ℂ, z.re = -12 → ∀ t ∈ ball (100:ℂ) 1,
      firstSide E M G z t = ((ε:ℤ):ℂ) * firstSide E M G (-z) t) := by
  refine ⟨?_, ?_, ?_, first_uniform hG, fun z _ t _ => firstSide_reflect hG z t⟩
  · intro t ht
    have hd : DifferentiableOn ℂ (fun z => firstFactor E M z t) {z | |z.re| < 12} := by
      intro z hz
      exact (analytic_firstFactor_left E M (by
        have h : |z.re| < 12 := hz
        linarith [highT ht])).differentiableAt.differentiableWithinAt
    exact (((differentiableOn_const (t^2)).sub (differentiableOn_id.pow 2)).mul hd).mul
      (sum_left hG (highT ht))
  · intro t ht
    have hc : ContinuousOn (fun z => firstFactor E M z t) {z | |z.re| ≤ 12} := by
      intro z hz
      exact (analytic_firstFactor_left E M (by
        have h : |z.re| ≤ 12 := hz
        linarith [highT ht])).continuousAt.continuousWithinAt
    exact ((continuousOn_const.sub (continuousOn_id.pow 2)).mul hc).mul
      (sum_closed hG (highT ht))
  · intro z hz t ht
    exact (((analyticAt_id.pow 2).sub analyticAt_const).mul
      (analytic_firstFactor_right E M (by linarith [highT ht]))).mul (sum_right hG hz t ht)

#print axioms firstSide_strip
#print axioms first_hasSum_deriv
#print axioms first_sum_diff

end PrimeTwists.Moment
