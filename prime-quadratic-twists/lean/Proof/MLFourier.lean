import MLMellin
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Fourier.ZMod

/-!
# Periodic coefficients by finite Fourier inversion

The normalized Fourier coefficients have norm at most one. Their weighted
sum of r horizontal translates of a cusp form therefore costs at most a
factor r in the bound on the positive imaginary axis.
-/

noncomputable section

namespace PrimeTwists.Moment.PeriodicL

open UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup Filter Asymptotics Set
open scoped MatrixGroups Topology Real

variable {r : ℕ} [NeZero r]

private def weight (h : ℕ → ℂ) (j : ZMod r) : ℂ :=
  (r : ℂ)⁻¹ * ZMod.dft (fun k : ZMod r => h k.val) j

private theorem norm_weight {h : ℕ → ℂ} (hh : ∀ n, ‖h n‖ ≤ 1) (j : ZMod r) :
    ‖weight h j‖ ≤ 1 := by
  rw [weight, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀
    (Nat.cast_pos.mpr (NeZero.pos r)), mul_one, ZMod.dft_apply]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (r : ℝ) = ∑ _k : ZMod r, (1 : ℝ) := by simp [ZMod.card]
  rw [hcard]
  refine Finset.sum_le_sum fun k _ => ?_
  simpa only [norm_smul, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul] using hh k.val

private theorem inversion {h : ℕ → ℂ} (hp : Function.Periodic h r) (n : ℕ) :
    ∑ j : ZMod r, weight h j * ZMod.stdAddChar (j * (n : ZMod r)) = h n := by
  let u (k : ZMod r) := h k.val
  have he := congrFun (ZMod.dft.symm_apply_apply u) (n : ZMod r)
  rw [ZMod.invDFT_apply] at he
  have hn : u n = h n := by
    dsimp [u]
    rw [ZMod.val_natCast]
    have hmod := hp.nat_mul (n / r) (n % r)
    rw [Nat.cast_id, mul_comm (n / r), Nat.mod_add_div] at hmod
    exact hmod.symm
  rw [hn] at he
  simpa only [weight, u, smul_eq_mul, Finset.mul_sum, mul_assoc,
    mul_comm (ZMod.stdAddChar _)] using he

private def point (j : ZMod r) (y : ℝ) : ℍ :=
  ((j.val : ℝ) / r) +ᵥ ofComplex (Complex.I * y)

private theorem point_im (j : ZMod r) {y : ℝ} (hy : 0 < y) :
    (point j y).im = y := by
  simp [point, ofComplex_apply_of_im_pos, hy, ← coe_im]

omit [NeZero r] in
private theorem point_continuous (j : ZMod r) : ContinuousOn (point j) (Ioi 0) :=
  (isometry_real_vadd _).continuous.comp_continuousOn continuousOn_ofComplex_I_mul

private theorem q_power (j : ZMod r) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Function.Periodic.qParam 1 (point j y) ^ n =
      ZMod.stdAddChar (j * (n : ZMod r)) * ↑(Real.exp (-(2 * π * n) * y)) := by
  have hcast : (↑((j.val * n : ℕ) : ℤ) : ZMod r) = j * (n : ZMod r) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.stdAddChar_coe, Complex.ofReal_exp, ← Complex.exp_add,
    Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  simp only [point, coe_vadd, ofComplex_apply_of_im_pos
    (show 0 < (Complex.I * (y : ℂ)).im by simpa)]
  push_cast
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

theorem widthOne (N : ℕ) [NeZero N] : (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
  simp

variable {N : ℕ} [NeZero N] (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)

/-- The Fourier combination needed to realize multiplication by h on
the q-expansion, evaluated along the positive imaginary axis. -/
def periodicSum (r : ℕ) [NeZero r] (h : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ j : ZMod r, weight h j * f (point j y)

omit [NeZero N] in
theorem continuous_periodicSum (r : ℕ) [NeZero r] (h : ℕ → ℂ) :
    ContinuousOn (periodicSum f r h) (Ioi 0) := by
  unfold periodicSum
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
    ((show Continuous f by fun_prop).comp_continuousOn (point_continuous j))

theorem hasSum_periodicSum {h : ℕ → ℂ} (hp : Function.Periodic h r)
    (y : ℝ) (hy : 0 < y) :
    HasSum (fun n : ℕ => ((qExpansion 1 f).coeff n * h n) *
      ↑(Real.exp (-(2 * π * n) * y))) (periodicSum f r h y) := by
  have hq (j : ZMod r) := (ModularForm.hasSum_qExpansion f one_pos
    (widthOne N) (point j y)).mul_left (weight h j)
  apply (hasSum_sum (s := Finset.univ) (fun j _ => hq j)).congr_fun
  intro n
  rw [← inversion hp n, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [q_power j hy]
  ring

/-- Combine the Petersson bound at every height and exponential decay
at infinity into one majorant, uniform in the real part. -/
theorem envelope_cusp : ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ,
    ‖f z‖ ≤ C * Real.exp (-z.im) / z.im := by
  obtain ⟨B, hB⟩ := CuspFormClass.exists_bound f
  obtain ⟨A, hA, hdecay⟩ := (CuspFormClass.exp_decay_atImInfty f one_pos (widthOne N)).exists_pos
  rw [isBigOWith_iff, atImInfty, eventually_comap, eventually_atTop] at hdecay
  obtain ⟨T, hT⟩ := hdecay
  let C := max A (|B| * Real.exp T)
  have hAC : A ≤ C := le_max_left _ _
  refine ⟨C, hA.trans_le hAC, fun z => ?_⟩
  have hz := z.im_pos
  rcases le_total T z.im with h | h
  · have he := hT z.im h z rfl
    rw [div_one, Real.norm_of_nonneg (Real.exp_pos _).le] at he
    have hπ : -2 * π * z.im ≤ -z.im + -z.im := by nlinarith [Real.two_le_pi]
    calc
      _ ≤ A * Real.exp (-2 * π * z.im) := he
      _ ≤ C * Real.exp (-z.im + -z.im) :=
        mul_le_mul hAC (Real.exp_le_exp.mpr hπ) (Real.exp_pos _).le (hA.trans_le hAC).le
      _ = C * Real.exp (-z.im) / Real.exp z.im := by
        rw [Real.exp_add, Real.exp_neg]; ring
      _ ≤ _ := div_le_div_of_nonneg_left
        (mul_nonneg (hA.trans_le hAC).le (Real.exp_pos _).le) hz
        (by linarith [Real.add_one_le_exp z.im])
  · have h₀ := hB z
    norm_num at h₀
    refine h₀.trans (div_le_div_of_nonneg_right ?_ hz.le)
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul (le_abs_self B) (Real.exp_le_exp.mpr h)
      (Real.exp_pos _).le (abs_nonneg _)).trans (le_max_right _ _)

omit [NeZero N] in
theorem envelope_periodicSum (r : ℕ) [NeZero r] {h : ℕ → ℂ} (hh : ∀ n, ‖h n‖ ≤ 1)
    {C : ℝ} (hC : ∀ z : ℍ, ‖f z‖ ≤ C * Real.exp (-z.im) / z.im) :
    Envelope (periodicSum f r h) (C * r) := by
  intro y hy
  unfold periodicSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : ZMod r, C * Real.exp (-y) / y := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_weight hh j)).trans
        (by simpa only [point_im j hy] using hC (point j y))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

#print axioms hasSum_periodicSum
#print axioms envelope_cusp
#print axioms envelope_periodicSum

end PrimeTwists.Moment.PeriodicL
