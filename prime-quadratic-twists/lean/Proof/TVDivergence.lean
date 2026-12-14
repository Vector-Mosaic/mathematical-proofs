import TVLower
import TVFourier

/-!
# Divergence at the weight-two second moment

If the squares of a(n)/n had finite sum, dominated convergence would
make the horizontal means of y² |f(x+iy)|² tend to zero. The disjoint
intervals coming from the lower rows of Γ₁(N) give a positive uniform
lower bound for the same means.
-/

noncomputable section
namespace PrimeTwists.Moment
open MeasureTheory Filter UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped Classical Real Topology UpperHalfPlane MatrixGroups

variable {N : ℕ} [NeZero N] (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)

private def damped (y : ℝ) (n : ℕ) : ℂ :=
  (y:ℂ) * (qExpansion 1 f).coeff n * (Real.exp (-(2*π*y*n)) : ℂ)

private theorem damped_expansion {y : ℝ} (hy : 0 < y) (x : ℝ) :
    HasSum (fun n => damped f y n * wave n x) ((y:ℂ) * f (line y hy x)) := by
  have h := _root_.ModularForm.hasSum_qExpansion f one_pos
    (one_mem_strictPeriods_Gamma1_map N) (line y hy x)
  refine (h.mul_left (y:ℂ)).congr_fun ?_
  intro n
  unfold damped wave Function.Periodic.qParam line
  simp only [Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
    Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  ring_nf
  simp [Complex.I_sq]

omit [NeZero N] in
private theorem damped_le {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ‖damped f y n‖^2 ≤ ‖(qExpansion 1 f).coeff n‖^2 / (n : ℝ)^2 := by
  rcases eq_or_ne n 0 with h | h
  · subst n
    simp [damped, CuspFormClass.qExpansion_coeff_zero f one_pos
      (one_mem_strictPeriods_Gamma1_map N)]
  have hn : 0 < (n : ℝ) := by positivity
  have h₀ : y*n ≤ Real.exp (2*π*y*n) := by
    apply le_trans _ (Real.add_one_le_exp _)
    have hl := mul_le_mul_of_nonneg_right
      (show (1:ℝ) ≤ 2*π by linarith [Real.pi_gt_three]) (mul_pos hy hn).le
    linarith
  rw [← div_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [damped, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hy.le, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
    ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hn]
  calc
    _ = ‖(qExpansion 1 f).coeff n‖ * (y*n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₀ (norm_nonneg _)

private theorem horizontal_mean {y : ℝ} (hy : 0 < y)
    (hs : Summable fun n : ℕ => ‖(qExpansion 1 f).coeff n‖^2 / (n : ℝ)^2) :
    (∫ x in Set.Ioc (0 : ℝ) 65, (y * ‖f (line y hy x)‖)^2) =
      65 * ∑' n, ‖damped f y n‖^2 := by
  have h₁ : Summable fun n => ‖damped f y n‖ := by
    simpa only [norm_mul, wave_norm, mul_one] using
      (summable_norm_iff.mpr (damped_expansion f hy 0).summable)
  have h₂ := Summable.of_nonneg_of_le (fun n => sq_nonneg _) (damped_le f hy) hs
  simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le] using
    series_mean (damped f y) h₁ h₂ _ (damped_expansion f hy)

/-- The squared norms of the positive Fourier coefficients divided by
their indices squared have infinite sum. The zeroth term is zero. -/
theorem qExpansion_diverges (hf : f ≠ 0) :
    ¬ Summable (fun n : ℕ => ‖(qExpansion 1 f).coeff n‖^2 / (n : ℝ)^2) := by
  intro hs
  obtain ⟨H,b,hH,hb,hband⟩ := high_band f hf
  have hp : 0 < H := by linarith
  have ht := height_zero N hp
  have hd (n : ℕ) : Tendsto (fun R => ‖damped f (height N R H) n‖^2) atTop (𝓝 0) := by
    have ex : Continuous (fun y : ℝ => (Real.exp (-(2*π*y*n)) : ℂ)) := by fun_prop
    have hc : Continuous (fun y => ‖damped f y n‖^2) :=
      ((Complex.continuous_ofReal.mul continuous_const).mul ex).norm.pow 2
    have hz : ‖damped f 0 n‖^2 = 0 := by simp [damped]
    have hm := (hc.tendsto 0).comp ht
    rw [hz] at hm
    exact hm
  have ht' : Tendsto (fun R => 65 * ∑' n, ‖damped f (height N R H) n‖^2) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) hs hd
      (by
        filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
        intro n
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact damped_le f (height_pos N hp hR) n)
    simpa only [tsum_zero, mul_zero] using h.const_mul 65
  have hle : b / (H * (N:ℝ)^2) ≤ 0 := by
    apply ge_of_tendsto ht'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
    rw [← horizontal_mean f (height_pos N hp hR) hs]
    exact mean_lower f hH hb hband hR
  have hn := NeZero.pos N
  exact (not_lt_of_ge hle) (by positivity)

#print axioms qExpansion_diverges

end PrimeTwists.Moment
