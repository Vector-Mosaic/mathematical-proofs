import PrimeTwists.RootFormula

/-!
# Uniform vertical-strip bound for a weight-two Fricke eigenform

Fourteen powers of decay suffice on the half strip of width twelve.
The elementary exponential-series estimate costs fourteen powers of
the square root of the level, independently of the form.
-/

noncomputable section
namespace PrimeTwists.Moment
open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup TauCeti MeasureTheory Set
open scoped MatrixGroups Topology Real ModularForm

private theorem term_bound {u : ℝ} (hu : 0 < u) {a : ℂ}
    {n : ℕ} (ha : ‖a‖ ≤ (n : ℝ)^2) :
    ‖a‖ * Real.exp (-2 * π * u) ^ n ≤
      ((Nat.factorial 14 : ℝ) / u^14) * (1 / (n : ℝ)^12) := by
  by_cases hn : n = 0
  · subst n
    simp at ha
    simp [ha]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← Real.exp_nat_mul, show (n : ℝ) * (-2 * π * u) = -((n : ℝ)*u*(2*π)) by ring,
    Real.exp_neg]
  have he : ((n : ℝ)*u)^14 / Nat.factorial 14 ≤ Real.exp ((n : ℝ)*u*(2*π)) :=
    (Real.pow_div_factorial_le_exp _ (by positivity) _).trans (Real.exp_le_exp.mpr
      (le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])))
  calc
    _ ≤ (n : ℝ)^2 * (((n : ℝ)*u)^14 / Nat.factorial 14)⁻¹ :=
      mul_le_mul ha (inv_anti₀ (by positivity) he) (by positivity) (by positivity)
    _ = _ := by field_simp

private def coeffConstant : ℝ :=
  Nat.factorial 14 * ∑' n : ℕ, (1 / (n : ℝ)^12)

private theorem coeffConstant_nonneg : 0 ≤ coeffConstant := by
  unfold coeffConstant
  positivity

variable {N : ℕ} [NeZero N] (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)

private theorem axis_bound (hq : ∀ n : ℕ, ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ)^2)
    {u : ℝ} (hu : 0 < u) : ‖resToImagAxis f u‖ ≤ coeffConstant / u^14 := by
  rw [resToImagAxis_of_pos _ hu]
  let τ : ℍ := ⟨Complex.I * (u : ℂ), by simpa using hu⟩
  have hsum := _root_.ModularForm.hasSum_qExpansion f one_pos (one_mem_strictPeriods_Gamma1_map N) τ
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 12)).hasSum.mul_left
    ((Nat.factorial 14 : ℝ) / u^14)
  have he : ((Nat.factorial 14 : ℝ) / u^14) * ∑' n : ℕ, (1 / (n : ℝ)^12) =
      coeffConstant / u^14 := by unfold coeffConstant; ring
  rw [← he]
  apply hsum.norm_le_of_bounded hs
  intro n
  rw [norm_mul, norm_pow, Function.Periodic.norm_qParam, div_one]
  simpa [τ] using term_bound hu (hq n)

private theorem scaled_axis_bound (hq : ∀ n : ℕ, ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ)^2)
    {t : ℝ} (ht : 0 < t) :
    ‖resToImagAxis f (t / √N)‖ ≤ (coeffConstant * (√N)^14) / t^14 := by
  have hN := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N)
  apply (axis_bound f hq (div_pos ht hN)).trans_eq
  rw [div_pow, div_div_eq_mul_div]

private theorem axis_reflect {w : ℤˣ}
    (hw : normalizedFrickeOperatorCusp 2 f = (-((w : ℤ) : ℂ)) • f)
    {t : ℝ} (ht : 0 < t) :
    ‖resToImagAxis f (t / √N)‖ =
      (t^2)⁻¹ * ‖resToImagAxis f (1 / t / √N)‖ := by
  have he := resToImagAxis_slash_frickeGL (N := N) (k := 2) (t := t) (f : ℍ → ℂ)
  rw [← coe_fricke_weight_two, hw, FunLike.coe_smul, resToImagAxis_smul, Pi.smul_apply,
    smul_eq_mul] at he
  have he' := congrArg norm he
  have hn : ‖(-((w : ℤ) : ℂ))‖ = 1 := by
    rcases Int.units_eq_one_or w with rfl | rfl <;> simp
  rw [norm_mul, hn, one_mul] at he'
  simp only [sub_self, zpow_neg, zpow_ofNat, pow_zero] at he'
  simpa [abs_of_pos ht] using he'

private theorem kernel_bound {F : ℝ → ℂ} {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ t : ℝ, 0 < t → ‖F t‖ ≤ A / t^14)
    (he : ∀ t : ℝ, 0 < t → ‖F t‖ = (t^2)⁻¹ * ‖F (1 / t)‖)
    {z : ℂ} (hz : |z.re| ≤ 12) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ)^z • F t‖ ≤ 2 * A * (1 + t^2)⁻¹ := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  rcases le_total 1 t with h | h
  · have hpow : t ^ z.re ≤ t ^ (12 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (by simpa using (abs_le.mp hz).2)
    calc
      _ ≤ t^12 * (A / t^14) := mul_le_mul hpow (hf t ht) (norm_nonneg _) (by positivity)
      _ = A / t^2 := by field_simp
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h (n := 2)) ha]
  · have hpow : t ^ z.re ≤ (t ^ (12 : ℕ))⁻¹ := by
      have H := Real.rpow_le_rpow_of_exponent_ge ht h (abs_le.mp hz).1
      rw [Real.rpow_neg ht.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast] at H
      exact H
    rw [he t ht]
    calc
      _ ≤ (t^12)⁻¹ * ((t^2)⁻¹ * (A / (1/t)^14)) :=
        mul_le_mul hpow (mul_le_mul_of_nonneg_left (hf _ (one_div_pos.mpr ht)) (by positivity))
          (by positivity) (by positivity)
      _ = A := by field_simp
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ ht.le h (n := 2)) ha]

private def stripConstant : ℝ :=
  2 * coeffConstant * (∫ t : ℝ in Ioi 0, (1 + t^2)⁻¹)

private theorem stripConstant_nonneg : 0 ≤ stripConstant := by
  unfold stripConstant
  have := coeffConstant_nonneg
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

private theorem strip_bound (hq : ∀ n : ℕ, ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ)^2)
    {w : ℤˣ} (hw : normalizedFrickeOperatorCusp 2 f = (-((w : ℤ) : ℂ)) • f)
    {z : ℂ} (hz : |z.re| ≤ 12) :
    ‖CuspForm.frickeCompletedL f (N.toPNat (NeZero.pos N)) (1+z)‖ ≤
      stripConstant * (√N)^14 := by
  let F (t : ℝ) := resToImagAxis f (t / √N)
  let A := coeffConstant * (√N)^14
  have ha : 0 ≤ A := mul_nonneg coeffConstant_nonneg (by positivity)
  have hh : Integrable (fun t : ℝ => 2 * A * (1 + t^2)⁻¹) (volume.restrict (Ioi 0)) :=
    integrable_inv_one_add_sq.integrableOn.const_mul _
  change ‖mellin F (1+z)‖ ≤ _
  rw [mellin, add_sub_cancel_left]
  apply le_trans (norm_integral_le_of_norm_le hh ?_)
  · rw [integral_const_mul, stripConstant]
    unfold A
    exact le_of_eq (by ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact kernel_bound (F := F) ha (fun _ => scaled_axis_bound f hq)
      (fun _ => axis_reflect f hw) hz ht

/-- One bound for the completions at every level. It depends only on the
coefficient majorant and is independent of the imaginary part. -/
theorem uniform_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℕ} [NeZero M]
      (g : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2),
      (∀ n : ℕ, ‖(qExpansion 1 g).coeff n‖ ≤ (n : ℝ)^2) → ∀ {w : ℤˣ},
      normalizedFrickeOperatorCusp 2 g = (-((w : ℤ) : ℂ)) • g →
      ∀ z : ℂ, |z.re| ≤ 12 →
        ‖CuspForm.frickeCompletedL g (M.toPNat (NeZero.pos M)) (1+z)‖ ≤ C * (√M)^14 := by
  refine ⟨stripConstant + 1, add_pos_of_nonneg_of_pos stripConstant_nonneg zero_lt_one, ?_⟩
  intro M hM g hq w hw z hz
  exact (strip_bound g hq hw hz).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

#print axioms uniform_strip
end PrimeTwists.Moment
