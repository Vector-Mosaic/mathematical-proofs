import MWArch
import MWZeta

/-!
# Removed Euler factors

At the center the good numerator is p+1−aₚ and is nonzero by Hasse.
At a singular prime the numerator is p−aₚ and the trace has absolute
value at most one. All factors involve only bounded powers on the strip.
-/

noncomputable section
namespace PrimeTwists.Moment

private theorem center_factor (E : ShortCurve) {p : ℕ} (hp : p.Prime) :
    denom E p ((p : ℂ)^(-(1+(0 : ℂ)))) ≠ 0 := by
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [add_zero, Complex.cpow_neg, Complex.cpow_one, denom, coeffE]
  by_cases hd : p ∣ conductor E
  · rw [ite_eq_left hd, zero_mul, add_zero]
    intro h
    have ha : (E.model.LFunction p : ℂ) = p := by
      rw [← div_eq_mul_inv] at h
      exact (div_eq_one_iff_eq hp₀).mp (sub_eq_zero.mp h).symm
    have he : E.model.LFunction p = (p : ℤ) := by exact_mod_cast ha
    have hb := singular_bound E p hp hd
    rw [he, Int.cast_natCast, abs_of_pos (by linarith)] at hb
    exact hp₁.not_ge hb
  · rw [ite_eq_right hd]
    have he : (1 : ℂ) - E.model.LFunction p * (p : ℂ)⁻¹ + (p : ℂ) * ((p : ℂ)⁻¹)^2 =
        ((p : ℂ) + 1 - E.model.LFunction p) / p := by
      field_simp
      ring
    rw [he]
    apply div_ne_zero _ hp₀
    intro h
    have ha : E.model.LFunction p = (p : ℤ) + 1 := by exact_mod_cast (sub_eq_zero.mp h).symm
    have hb := trace_bound E p hp
    rw [ha, Int.cast_add, Int.cast_natCast, Int.cast_one] at hb
    nlinarith [sq_pos_of_pos (sub_pos.mpr hp₁)]

theorem omitEuler_ne_zero (E : ShortCurve) (M : ℕ) : omitEuler E M 0 ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => center_factor E (Nat.prime_of_mem_primeFactors hp)

theorem analytic_omitEuler (E : ShortCurve) (M : ℕ) (z : ℂ) :
    AnalyticAt ℂ (omitEuler E M) z := by
  apply Finset.analyticAt_fun_prod (f := fun p u => denom E p ((p : ℂ)^(-(1+u))))
  intro p hp
  have hp₀ : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have h : AnalyticAt ℂ (fun u : ℂ => (p : ℂ)^(-(1+u))) z := by
    apply AnalyticAt.cpow analyticAt_const
    · fun_prop
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hp₀))
  exact (analyticAt_const.sub (analyticAt_const.mul h)).add (analyticAt_const.mul (h.pow 2))

private def majorant (E : ShortCurve) (p : ℕ) : ℝ :=
  1 + ‖coeffE E p‖ * (p : ℝ)^12 +
    ‖if p ∣ conductor E then 0 else (p : ℂ)‖ * ((p : ℝ)^12)^2

private theorem denom_bound (E : ShortCurve) {p : ℕ} (hp : p.Prime)
    {z : ℂ} (hz : |z.re| ≤ 12) :
    ‖denom E p ((p:ℂ)^(-(1+z)))‖ ≤ majorant E p := by
  have hX : ‖(p:ℂ)^(-(1+z))‖ ≤ (p : ℝ)^12 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le)
    norm_num
    linarith [(abs_le.mp hz).1]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le _ _).trans
    rw [norm_one, norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
  · rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hX _) (norm_nonneg _)

theorem omitEuler_bound (E : ShortCurve) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 12 → ‖omitEuler E M z‖ ≤ C := by
  refine ⟨∏ p ∈ M.primeFactors, majorant E p, Finset.prod_pos ?_, ?_⟩
  · intro p _
    unfold majorant
    positivity
  · intro z hz
    rw [omitEuler, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      fun _ hp => denom_bound E (Nat.prime_of_mem_primeFactors hp) hz

#print axioms analytic_omitEuler
#print axioms omitEuler_ne_zero
#print axioms omitEuler_bound

end PrimeTwists.Moment
