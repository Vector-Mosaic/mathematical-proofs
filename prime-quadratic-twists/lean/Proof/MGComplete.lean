import MGStrip
import MABounds
import PrimeTwists.Main

/-!
# Completed positive quadratic twists on a fixed square class

The primitive twist of the original form has level parameter N d²
and retains its Fricke eigenvalue. This determines the scale of the
completion directly without computing the conductor of the twisted curve.
-/

noncomputable section
namespace PrimeTwists.Moment
open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti
open scoped MatrixGroups Topology Real ModularForm

private theorem twist_form {w : ShortCurve → ℤˣ} (h : ModularInput conductor w)
    (E : ShortCurve) [NeZero (conductor E)] (d : ℕ) [NeZero d] (hd : (d : ℚ) ≠ 0) (hsq : Squarefree d)
    (hl : localClass (conductor E).primeFactors 1 d) :
    ∃ g : CuspForm ((Gamma1 (conductor E * d^2)).map (mapGL ℝ)) 2,
      (∀ n : ℕ, n ≠ 0 → (qExpansion 1 g).coeff n = ((E.twist d hd).model.LFunction n : ℂ)) ∧
      normalizedFrickeOperatorCusp 2 g = (-((w E : ℤ) : ℂ)) • g := by
  obtain ⟨hE, f, hf, hq, hw⟩ := h E
  have hd' : d ≠ 0 := by exact_mod_cast hd
  have : NeZero (d : ℤ).natAbs := ⟨hd'⟩
  have h4 : (d : ℤ) ≡ 1 [ZMOD 4] := hl.1.of_dvd (by decide)
  have hj : jacobiSym d (conductor E) = 1 := hl.jacobi_one (Finset.Subset.refl _)
  have hc : (d : ℤ).gcd (conductor E) = 1 := by
    by_contra hc
    exact one_ne_zero (hj.symm.trans (jacobiSym.eq_zero_iff_not_coprime.mpr hc))
  have hχ1 : kroneckerSym d (-(conductor E : ℤ)) = 1 := by
    rw [Seed.kronecker_neg_natCast h4 hE.out, Int.sign_natCast_of_ne_zero hd',
      Seed.dyadic, ite_eq_left hl.1, one_pow, hj, one_mul, one_mul]
  have hs := Int.squarefree_natCast.mpr hsq
  obtain ⟨hp,hχ,hcop,hv⟩ := genusChar_twist_data hs h4 hc
  obtain ⟨g,hg,hfr⟩ := exists_fricke_twist f hf hw (genusChar h4) hp hχ hcop
  rw [hv, hχ1, Int.cast_one, mul_one] at hfr
  refine ⟨g, ?_, hfr⟩
  intro n hn
  have hg' := E.goodAtDivisors_of_coprime (d := (d : ℤ)) hc
  have he : (E.twist d hd).model.LFunction n = kroneckerSym d n * E.model.LFunction n := by
    simpa only [Int.cast_natCast] using
      E.twist_LFunction (d := (d : ℤ)) (by exact_mod_cast hd) hs h4 hg' n
  rw [he, Int.cast_mul, hg, hq n hn, ← genusChar_apply h4, Int.cast_natCast]

private def scale (N : ℕ) : ℝ := √N / (2 * π)

private theorem scale_pos (N : ℕ) [NeZero N] : 0 < scale N :=
  div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))) Real.two_pi_pos

private theorem scaled_level (N d : ℕ) : scale (N * d^2) = (d : ℝ) * scale N := by
  rw [scale, scale, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg _)]
  ring

variable {N : ℕ} [NeZero N] (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)

private def shifted (z : ℂ) : ℂ :=
  CuspForm.frickeCompletedL f (N.toPNat (NeZero.pos N)) (1+z) / (scale N : ℂ)

private theorem shifted_entire : AnalyticOnNhd ℂ (shifted f) Set.univ := by
  apply Complex.analyticOnNhd_univ_iff_differentiable.mpr
  exact ((CuspForm.differentiable_frickeCompletedL f _).comp
    (differentiable_const (1 : ℂ) |>.add differentiable_id)).div_const _

private theorem shifted_fe {w : ℤˣ}
    (hw : normalizedFrickeOperatorCusp 2 f = (-((w : ℤ) : ℂ)) • f) (z : ℂ) :
    shifted f z = ((w : ℤ) : ℂ) * shifted f (-z) := by
  have he := CuspForm.frickeCompletedL_functional_equation_gamma1 f (1 + -z)
  rw [hw, CuspForm.frickeCompletedL_smul, Int.cast_ofNat,
    show (2 : ℂ) - (1 + -z) = 1 + z by ring] at he
  rw [shifted, shifted, he]
  norm_num [Complex.I_sq]
  ring

private theorem shifted_value (z : ℂ) (hz : -1 < z.re) :
    shifted f z = (scale N : ℂ)^z * Complex.Gamma (1+z) *
      ModularForm.L (by decide : (0 : ℤ) < 2) f (1+z) := by
  have hs : 0 < (1+z).re := by simp; linarith
  have hn : (scale N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos N).ne'
  rw [shifted, frickeCompletedL_eq_scale_mul f _ hs, completedL, add_sub_cancel_left]
  exact mul_div_cancel_left₀ _ hn

omit [NeZero N] in
private theorem coeff_bound (E : ShortCurve)
    (hq : ∀ n : ℕ, n ≠ 0 → (qExpansion 1 f).coeff n = (E.model.LFunction n : ℂ))
    (n : ℕ) : ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ)^2 := by
  by_cases hn : n = 0
  · subst n
    rw [CuspFormClass.qExpansion_coeff_zero f one_pos (one_mem_strictPeriods_Gamma1_map N)]
    simp
  rw [hq n hn]
  exact coarse E n

private theorem remove_scale (d : ℕ) [NeZero d] (C : ℝ) (Z : ℂ)
    (hZ : ‖Z‖ ≤ C * (√↑(N * d^2))^14) :
    ‖Z / (scale (N*d^2) : ℂ)‖ ≤ (C * (√N)^14 / scale N) * (d : ℝ)^13 := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale_pos _)]
  apply (div_le_div_of_nonneg_right hZ (scale_pos (N*d^2)).le).trans_eq
  rw [scaled_level, Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq hd.le]
  have hs := scale_pos N
  field_simp

/-- A uniform choice of constant for all locally split squarefree twists.
Dividing by the constant scale removes one power from the strip bound. -/
theorem twist_completion_pow {w : ShortCurve → ℤˣ} (h : ModularInput conductor w)
    (E : ShortCurve) (k : ℕ) (hk : 13 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (hd : (d : ℚ) ≠ 0),
      Squarefree d → localClass (conductor E).primeFactors 1 d →
      ∃ g H : ℂ → ℂ, Continues (E.twist d hd) g ∧ AnalyticOnNhd ℂ H Set.univ ∧
        (∀ z, H z = ((w E : ℤ) : ℂ) * H (-z)) ∧
        (∀ z : ℂ, -1 < z.re → H z = (d : ℂ)^z *
          ((Real.sqrt (conductor E) / (2*Real.pi) : ℝ) : ℂ)^z *
          Complex.Gamma (1+z) * g (1+z)) ∧
        ∀ z : ℂ, |z.re| ≤ 12 → ‖H z‖ ≤ C * (d : ℝ)^k := by
  obtain ⟨C,hC,hstrip⟩ := uniform_strip
  have : NeZero (conductor E) := (h E).choose
  have hN : (0 : ℝ) < conductor E := Nat.cast_pos.mpr (NeZero.pos _)
  have hc : 0 < C * (√(conductor E))^14 / scale (conductor E) :=
    div_pos (by positivity) (scale_pos _)
  refine ⟨_, hc, ?_⟩
  intro d hd hsq hl
  have : NeZero d := ⟨by exact_mod_cast hd⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.pos d)
  obtain ⟨g,hq,hw⟩ := twist_form h E d hd hsq hl
  refine ⟨_, _, continues_of_modular_coefficients g _ hq,
    shifted_entire g, shifted_fe g hw, ?_, ?_⟩
  · intro z hz
    rw [shifted_value g z hz, scaled_level, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (scale_pos _).le,
      Complex.ofReal_natCast]
    rfl
  · intro z hz
    have hb := hstrip g (coeff_bound g _ hq) hw z hz
    exact (remove_scale (N := conductor E) d C _ hb).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd1 hk) hc.le)

/-- The exponent used in the moment estimate. -/
theorem twist_completion {w : ShortCurve → ℤˣ} (h : ModularInput conductor w)
    (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (hd : (d : ℚ) ≠ 0),
      Squarefree d → localClass (conductor E).primeFactors 1 d →
      ∃ g H : ℂ → ℂ, Continues (E.twist d hd) g ∧ AnalyticOnNhd ℂ H Set.univ ∧
        (∀ z, H z = ((w E : ℤ) : ℂ) * H (-z)) ∧
        (∀ z : ℂ, -1 < z.re → H z = (d : ℂ)^z *
          ((Real.sqrt (conductor E) / (2*Real.pi) : ℝ) : ℂ)^z *
          Complex.Gamma (1+z) * g (1+z)) ∧
        ∀ z : ℂ, |z.re| ≤ 12 → ‖H z‖ ≤ C * (d : ℝ)^40 :=
  twist_completion_pow h E 40 (by decide)

#print axioms twist_completion

end PrimeTwists.Moment
