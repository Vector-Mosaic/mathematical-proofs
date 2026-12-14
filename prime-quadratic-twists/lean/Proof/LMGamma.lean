import LMBase
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The common factor in primitive reflection

Deligne's gamma identities remove the reciprocal real gamma factor.
In the resulting expression the complex Gamma function is evaluated
only in the open right half-plane. This also handles trivial zeros.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter
open scoped Classical Topology Real

private theorem avoid_poles {s : ℂ} (hs : s.re < 1) (n : ℕ) :
    1 - s ≠ -(n : ℂ) := by
  intro he
  have hr := congrArg Complex.re he
  rw [sub_re, one_re, neg_re, natCast_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Reflection written with cos for even characters and sin for odd
characters, both at the argument π(1−s)/2. -/
theorem K_eq (even : Prop) {s : ℂ} (hs : s.re < 1) :
    K even s = (s - 1) * (Gammaℂ (1 - s) *
      (if even then cos (π * (1 - s) / 2) else sin (π * (1 - s) / 2))) := by
  have ht : 0 < (1 - s).re := by rw [sub_re, one_re]; linarith
  unfold K
  split
  · rw [div_eq_mul_inv]
    have he := inv_Gammaℝ_one_sub (avoid_poles hs)
    rw [sub_sub_cancel] at he
    rw [he, mul_comm _ (Gammaℝ (1 - s))⁻¹, mul_inv_cancel_left₀ (Gammaℝ_ne_zero_of_re_pos ht)]
  · rw [div_eq_mul_inv]
    have he := inv_Gammaℝ_two_sub (avoid_poles hs)
    rw [show 2 - (1 - s) = s + 1 by ring] at he
    have ht' : 0 < (1 - s + 1).re := by rw [add_re, one_re]; linarith
    rw [he, mul_comm _ (Gammaℝ (1 - s + 1))⁻¹,
      mul_inv_cancel_left₀ (Gammaℝ_ne_zero_of_re_pos ht')]

theorem differentiableOn_K_lt_one (even : Prop) :
    DifferentiableOn ℂ (K even) {s : ℂ | s.re < 1} := by
  let f : ℂ → ℂ := fun s => (s - 1) * (Gammaℂ (1 - s) *
      (if even then cos (π * (1 - s) / 2) else sin (π * (1 - s) / 2)))
  have hf : DifferentiableOn ℂ f {s : ℂ | s.re < 1} := by
    intro z hz
    have ht : DifferentiableAt ℂ (fun z : ℂ => 1 - z) z := by fun_prop
    have hΓ : DifferentiableAt ℂ (fun z : ℂ => Gamma (1 - z)) z :=
      (differentiableAt_Gamma _ (avoid_poles hz)).comp z ht
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (2 * (π : ℂ)) ^ (-(1 - z))) z :=
      ht.neg.const_cpow (.inl (by exact_mod_cast (by positivity : (2 : ℝ) * π ≠ 0)))
    apply DifferentiableAt.differentiableWithinAt
    by_cases h : even
    · simp only [f, Gammaℂ, ite_eq_left h]
      fun_prop
    · simp only [f, Gammaℂ, ite_eq_right h]
      fun_prop
  exact hf.congr (fun _ hs => K_eq even hs)

theorem differentiableOn_K (even : Prop) :
    DifferentiableOn ℂ (K even) {s : ℂ | s.re < -3/2} :=
  (differentiableOn_K_lt_one even).mono (fun _ h => lt_trans h (by norm_num : (-3:ℝ)/2 < 1))

private theorem trig_le (even : Prop) (z : ℂ) :
    ‖if even then cos z else sin z‖ ≤ Real.exp |z.im| := by
  have h₁ : ‖exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp, mul_I_re]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  have h₂ : ‖exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp, mul_I_re, neg_im, neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  split
  · rw [cos, norm_div, Complex.norm_two]
    linarith [norm_add_le (exp (z * I)) (exp (-z * I))]
  · rw [sin, norm_div, Complex.norm_two, norm_mul, norm_I]
    linarith [norm_sub_le (exp (-z * I)) (exp (z * I))]

private theorem arg_le (s : ℂ) : |(π * (1 - s) / 2 : ℂ).im| ≤ 2 * ‖s‖ := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_im,
    one_im, zero_sub, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (two_pos : (0:ℝ) < 2)]
  nlinarith [Real.pi_lt_four, abs_im_le_norm s, norm_nonneg s, abs_nonneg s.im]

private theorem gamma_uniform :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℂ, 1/2 ≤ t.re → t.re ≤ 13 → ‖Gammaℂ t‖ ≤ M := by
  have hc : ContinuousOn Real.Gamma (Set.Icc (1 / 2) 13) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x hx =>
      (by linarith [hx.1] : (0 : ℝ) < x)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨2 * max 1 M, by positivity, ?_⟩
  intro t ht hu
  have ht' : 0 < t.re := by linarith
  have hΓ : ‖Gamma t‖ ≤ max 1 M :=
    (Complex.norm_Gamma_le_Gamma_re ht').trans
      ((le_abs_self _).trans ((hM t.re ⟨ht,hu⟩).trans (le_max_right _ _)))
  have hpow : ‖(2 * (π : ℂ)) ^ (-t)‖ ≤ 1 := by
    rw [show 2 * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (neg_nonpos.mpr ht'.le)
  rw [Gammaℂ, norm_mul, norm_mul, Complex.norm_two]
  calc
    _ ≤ 2 * 1 * max 1 M := by gcongr
    _ = _ := by ring

/-- An explicit exponential rate on a strip containing both the
critical line and the reflection range for the dual sums. -/
theorem K_strip :
    ∃ A : ℝ, 0 < A ∧ ∀ (even : Prop) (s : ℂ), -12 ≤ s.re → s.re ≤ 1/2 →
      ‖K even s‖ ≤ A * Real.exp (3 * ‖s‖) := by
  obtain ⟨M, hM, hΓ⟩ := gamma_uniform
  refine ⟨M, hM, ?_⟩
  intro even s hl hu
  have h₁ : ‖s - 1‖ ≤ Real.exp ‖s‖ :=
    (norm_sub_le _ _).trans (by rw [norm_one]; exact Real.add_one_le_exp _)
  have h₂ := hΓ (1 - s) (by rw [sub_re, one_re]; linarith) (by rw [sub_re, one_re]; linarith)
  have h₃ := (trig_le even (π * (1 - s) / 2)).trans (Real.exp_le_exp.mpr (arg_le s))
  rw [K_eq even (by linarith), norm_mul, norm_mul]
  calc
    _ ≤ Real.exp ‖s‖ * (M * Real.exp (2 * ‖s‖)) := by gcongr
    _ = _ := by rw [show 3 * ‖s‖ = ‖s‖ + 2 * ‖s‖ by ring, Real.exp_add]; ring

theorem K_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (even : Prop) (s : ℂ), -12 ≤ s.re → s.re ≤ -3/2 →
      ‖K even s‖ ≤ C * Real.exp (C * ‖s‖) := by
  obtain ⟨A, hA, ha⟩ := K_strip
  refine ⟨max A 3, by positivity, ?_⟩
  intro even s hl hu
  apply (ha even s hl (by linarith)).trans
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) (Real.exp_pos _).le
    (by positivity)

#print axioms K_eq
#print axioms differentiableOn_K
#print axioms K_strip
#print axioms K_bound

end PrimeTwists.Moment
