import MEBase

/-!
# Nonzero local denominators on the initial line

We work well inside absolute convergence. The elementary margins below
also give a uniform bound on the quotient used in removing Euler factors.
-/
noncomputable section
namespace PrimeTwists.Moment

variable (E : ShortCurve) (b : ℕ) {p : ℕ}

theorem localX_small (hp : p.Prime) {z : ℂ} (hz : 10 < z.re) :
    (p:ℝ) * ‖localX b p z‖ ≤ 1/16 := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hj : ‖(jacobiSym (b:ℤ) p : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy b p with he|he|he <;> simp [he]
  rw [localX, norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos]
  calc
    _ ≤ (p:ℝ) * (1 * (p:ℝ)^(-(5:ℝ))) := by
      have hex : (-(1+z)).re ≤ -(5:ℝ) := by norm_num; linarith
      gcongr
      linarith
    _ = 1/(p:ℝ)^4 := by
      rw [one_mul, Real.rpow_neg hp₀.le, Real.rpow_ofNat]
      field_simp
    _ ≤ 1/(2:ℝ)^4 := by gcongr
    _ = _ := by norm_num

theorem trace_localX (hp : p.Prime) {z : ℂ} (hz : 10 < z.re) :
    ‖coeffE E p * localX b p z‖ ≤ 1/8 := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have h₀ : ‖coeffE E p‖ ≤ 2 * Real.sqrt p := by
    simpa [coeffE, one_add_one_eq_two] using prime_bound E p hp 1
  have h : ‖coeffE E p‖ ≤ 2 * (p:ℝ) := by
    refine h₀.trans ?_
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  rw [norm_mul]
  nlinarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (localX b p z)), localX_small b hp hz]

theorem twistDenom_close (hp : p.Prime) {z : ℂ} (hz : 10 < z.re) :
    ‖1 - twistDenom E b p z‖ ≤ 1/4 := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hx := localX_small b hp hz
  have hx' : ‖localX b p z‖ ≤ 1 := by nlinarith [norm_nonneg (localX b p z)]
  have hg : ‖(if p ∣ conductor E then 0 else (p:ℂ))‖ ≤ (p:ℝ) := by
    split <;> simp
  rw [twistDenom, denom, sub_add_eq_sub_sub, sub_sub_cancel]
  apply le_trans (norm_sub_le ..)
  refine (add_le_add (trace_localX E b hp hz) (d := (1/16:ℝ)) ?_).trans ?_
  · rw [norm_mul, norm_pow]
    exact (mul_le_mul hg (show ‖localX b p z‖^2 ≤ ‖localX b p z‖ by nlinarith [norm_nonneg (localX b p z)]) (by positivity) (by positivity)).trans hx
  · norm_num

theorem twistDenom_nonzero (hp : p.Prime) {z : ℂ} (hz : 10 < z.re) :
    twistDenom E b p z ≠ 0 := by
  intro h
  have hh := twistDenom_close E b hp hz
  norm_num [h] at hh

theorem numerator_large (hp : p.Prime) {z t : ℂ} (hz : 10 < z.re) (ht : 70 < t.re) :
    1/2 ≤ ‖numerator E b p z t‖ := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hadj : ‖adjust p t‖ ≤ 2 :=
    (adjust_bound hp (show -(1/8) ≤ t.re by linarith)).trans
      (mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hp₁ (by norm_num)))
  have hb := trace_localX E b hp hz
  rw [numerator, mul_assoc]
  have hl := norm_sub_norm_le (1:ℂ) (adjust p t * (coeffE E p * localX b p z))
  rw [norm_one, norm_mul] at hl
  nlinarith [mul_le_mul hadj hb (norm_nonneg _) (by norm_num)]

end PrimeTwists.Moment
