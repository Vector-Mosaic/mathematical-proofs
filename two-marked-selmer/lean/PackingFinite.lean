import PackingZonal
import CodeRate
import KernelRank

/-! # A finite spherical code bound

On the unit sphere, multiplying a row polynomial by the scalar product acts
tridiagonally on the normalized kernels. A coefficientwise spectral inequality
then gives the *second* positive kernel used by the trace and rank argument. -/

noncomputable section
namespace TwoMarked.Packing

open MvPolynomial Finset CodeRate

variable {n k : ℕ} {w : ℕ → ℝ}

/-- Expansion coefficients after multiplication by the scalar product minus t. -/
def shifted (n : ℕ) (w : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  a n (j-1) * w (j-1) + b n (j+1) * w (j+1) - t*w j

private theorem shift_sum (n : ℕ) (hw : w 0 = 0) (hz : ∀ j, k < j → w j = 0)
    (t : ℝ) (p : ℕ → ℝ) :
    ∑ j ∈ range (k+1+1), shifted n w t j * p j =
      ∑ j ∈ range (k+1), w j * (a n j * p (j+1) + b n j * p (j-1) - t*p j) := by
  have hf : ∑ j ∈ range (k+1+1), a n (j-1) * w (j-1) * p j =
      ∑ j ∈ range (k+1), w j * (a n j * p (j+1)) := by
    rw [sum_range_succ', Nat.zero_sub, hw, mul_zero, zero_mul, add_zero]
    exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel]; ring
  have hb : ∑ j ∈ range (k+1+1), b n (j+1) * w (j+1) * p j =
      ∑ j ∈ range (k+1), w j * (b n j * p (j-1)) := by
    rw [sum_range_succ, hz _ (by omega), mul_zero, zero_mul, add_zero,
      sum_range_succ, hz _ (by omega), mul_zero, zero_mul, add_zero,
      sum_range_succ', hw, zero_mul, add_zero]
    exact sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel]; ring
  have ht : ∑ j ∈ range (k+1+1), t * w j * p j =
      ∑ j ∈ range (k+1), w j * (t * p j) := by
    rw [sum_range_succ, hz _ (by omega), mul_zero, zero_mul, add_zero]
    exact sum_congr rfl fun _ _ => by ring
  simp only [shifted, sub_mul, add_mul, mul_sub, mul_add, sum_sub_distrib,
    sum_add_distrib, hf, hb, ht]

theorem shifted_mix (hn : 3 ≤ n) (hw : w 0 = 0) (hz : ∀ j, k < j → w j = 0)
    (t : ℝ) (x y : Point n) (hy : dp y y = 1) :
    eval y (mix (shifted n w t) (k+1) x) = (dp x y - t) * eval y (mix w k x) := by
  simp only [mix, map_sum, map_mul, eval_C]
  rw [shift_sum n hw hz t (fun j => eval y (normalized x j)), mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← normalized_step hn x y hy j]
  ring

/-- A finite bound, valid for every nonnegative sequence satisfying the
coefficient inequality. The sequence and the spectral gap are arbitrary. -/
theorem finite_code {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hn : 3 ≤ n)
    {ι : Type*} [Fintype ι] (x : ι → Point n)
    (hu : ∀ i, dp (x i) (x i) = 1)
    (hs : ∀ i j, i ≠ j → dp (x i) (x j) ≤ c) :
    FiniteBound n c (Fintype.card ι) := by
  intro η k w hη _ h₀ hw hz hL hrec
  have hp : ∀ j, 0 ≤ shifted n w (c+η) j := fun j => sub_nonneg.mpr (hrec j)
  refine code_bound x (fun i => mix w k (x i)) (fun i => degree_mix _ _ _)
    (fun i => mix_diag hn _ _ (hu i)) hL hc hc1 hη
    (Matrix.of fun i j => eval (x j) (mix w k (x i))) (fun _ _ => rfl)
    (mix_psd hn w hw k x hu) ?_ hu hs
  convert mix_psd hn _ hp (k+1) x hu using 1
  ext i j
  exact (shifted_mix hn h₀ hz _ (x i) (x j) (hu j)).symm

end TwoMarked.Packing
