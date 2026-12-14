import Mathlib

/-!
# Horizontal means of absolutely convergent Fourier series

Use the integer interval from the packing argument. Orthogonality
first gives the identity for a finite polynomial.
-/

noncomputable section
namespace PrimeTwists.Moment
open MeasureTheory Filter Set Finset
open scoped Real Topology ComplexConjugate

def wave (n : ℕ) (x : ℝ) := Complex.exp ((n:ℂ) * (2*π*Complex.I) * x)

theorem wave_norm (n : ℕ) (x : ℝ) : ‖wave n x‖ = 1 := by
  simp [wave, Complex.norm_exp]

theorem wave_continuous (n : ℕ) : Continuous (wave n) := by
  unfold wave
  fun_prop

private theorem wave_pair (m n : ℕ) :
    (∫ x in Set.Ioc (0 : ℝ) 65, wave m x * conj (wave n x)) =
      if m = n then (65:ℂ) else 0 := by
  by_cases h : m = n
  · subst n
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, wave_norm,
      Real.volume_real_Ioc]
  rw [ite_eq_right h]
  let c := ((m:ℂ) - n) * (2*π*Complex.I)
  have hc : c ≠ 0 := by
    apply mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h))
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  have he : (fun x : ℝ => wave m x * conj (wave n x)) =
      fun x : ℝ => Complex.exp (c * x) := by
    funext x
    simp only [wave, ← Complex.exp_conj, map_mul, map_natCast, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add]
    congr 1
    unfold c
    ring
  have h65 : Complex.exp (c * 65) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (((m:ℤ) - n) * 65) using 2
    unfold c
    push_cast
    ring
  rw [he, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 65),
    integral_exp_mul_complex hc]
  simp [h65]

private theorem pair_mean (b : ℕ → ℂ) (m n : ℕ) :
    (∫ x in Set.Ioc (0 : ℝ) 65, b m * wave m x * conj (b n * wave n x)) =
      if m = n then (65:ℂ) * (‖b m‖:ℂ)^2 else 0 := by
  have he : (fun x => b m * wave m x * conj (b n * wave n x)) =
      fun x => (b m * conj (b n)) * (wave m x * conj (wave n x)) := by
    funext x
    rw [map_mul]
    ring
  rw [he, integral_const_mul, wave_pair]
  split_ifs with h
  · subst n
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, mul_comm]
  · simp

theorem finite_mean (b : ℕ → ℂ) (s : Finset ℕ) :
    (∫ x in Set.Ioc (0 : ℝ) 65, ‖∑ n ∈ s, b n * wave n x‖^2) =
      65 * ∑ n ∈ s, ‖b n‖^2 := by
  have hi (m n : ℕ) : IntegrableOn
      (fun x => b m * wave m x * conj (b n * wave n x)) (Set.Ioc 0 65) := by
    apply Continuous.integrableOn_Ioc
    have hm := wave_continuous m
    have hn := wave_continuous n
    fun_prop
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum s (fun n _ => hi m n)]
    simp only [pair_mean]
    simp [hm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · exact fun m _ => integrable_finsetSum _ (fun n _ => hi m n)

theorem series_mean (b : ℕ → ℂ) (hb : Summable fun n => ‖b n‖)
    (hs : Summable fun n => ‖b n‖^2) (F : ℝ → ℂ)
    (hf : ∀ x, HasSum (fun n => b n * wave n x) (F x)) :
    (∫ x in Set.Ioc (0 : ℝ) 65, ‖F x‖^2) = 65 * ∑' n, ‖b n‖^2 := by
  let P (m : ℕ) (x : ℝ) := ‖∑ n ∈ Finset.range m, b n * wave n x‖^2
  have hp (m : ℕ) : Continuous (P m) :=
    (continuous_finsetSum _ (fun n _ => continuous_const.mul (wave_continuous n))).norm.pow 2
  have hle (m : ℕ) (x : ℝ) : ‖P m x‖ ≤ (∑' n, ‖b n‖)^2 := by
    unfold P
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    simpa only [norm_mul, wave_norm, mul_one] using
      hb.sum_le_tsum (Finset.range m) (fun n _ => norm_nonneg _)
  have hint : Tendsto (fun m => ∫ x in Set.Ioc (0 : ℝ) 65, P m x) atTop
      (𝓝 (∫ x in Set.Ioc (0 : ℝ) 65, ‖F x‖^2)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (∑' n, ‖b n‖)^2)
      (fun m => (hp m).aestronglyMeasurable) (integrableOn_const measure_Ioc_lt_top.ne)
      (fun m => ae_of_all _ (hle m)) (ae_of_all _ fun x => (hf x).tendsto_sum_nat.norm.pow 2)
  have hsum : Tendsto (fun m => ∫ x in Set.Ioc (0 : ℝ) 65, P m x) atTop
      (𝓝 (65 * ∑' n, ‖b n‖^2)) := by
    simp only [P, finite_mean]
    exact hs.hasSum.tendsto_sum_nat.const_mul _
  exact tendsto_nhds_unique hint hsum

#print axioms series_mean

end PrimeTwists.Moment
