import PowerSaving
import FieldTailApply

/-!
# Power saving from the cubic-field cutoff

The mass estimate is in terms of the integral twelfth root H. Since
N^(1/12) ≤ 2H for H ≥ 1, the exponent 8 − 7.93 survives unchanged.
-/

noncomputable section
namespace TwoMarked.Power

open Filter TwoMarked.ClassBound TwoMarked.FieldTail TwoMarked.Exhaust TwoMarked.Moving
open scoped Classical

private theorem compare_root {N : ℕ} (hr : 1 ≤ (Nat.nthRoot 12 N : ℝ))
    (hn : 1 ≤ Flags.size N) :
    (Nat.nthRoot 12 N : ℝ) ^ (-(0.07 : ℝ)) ≤
      (2 : ℝ) ^ (0.07 : ℝ) * Flags.size N ^ (-(0.07 : ℝ)) := by
  have h := Real.rpow_le_rpow (by linarith : 0 ≤ Flags.size N)
    (Flags.size_le N (by exact_mod_cast hr)) (by norm_num : (0 : ℝ) ≤ 0.07)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h
  have hp : 0 < Flags.size N := by linarith
  have hu : 0 < (Nat.nthRoot 12 N : ℝ) := by linarith
  rw [Real.rpow_neg hu.le, Real.rpow_neg hp.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_eq_div, div_le_iff₀ (by positivity)]
  exact h

theorem cubic {m : ℕ} [NeZero m] {u : Coverage.Quad m} (hu : Exhaust.Witnessed u) :
    Saves (fun N => Moving.total (Exhaust.unitFamily u) Moving.weight Moving.field N /
      (Nat.nthRoot 12 N : ℝ)^8) := by
  obtain ⟨A,hA,ha⟩ := arithmetic m u hu points_bound pointwise_bound
  obtain ⟨B,hB,tr⟩ := trace_zero_count
  obtain ⟨C,hC,hc⟩ := dyadic ClassBound.Reduce.raw_bases A hA
  let H (N : ℕ) := (Nat.nthRoot 12 N : ℝ)
  have ht : Tendsto H atTop atTop := tendsto_natCast_atTop_atTop.comp Frequency.root_atTop
  let D := 3^14 * B * A^6 * C^10
  have hD : 0 < D := by
    have : 0 < A := by linarith
    unfold D
    positivity
  refine ⟨0.07, D * 2 ^ (0.07 : ℝ), by norm_num, by positivity, ?_⟩
  filter_upwards [ha, ht.eventually hc, ht.eventually (eventually_ge_atTop 1),
    Flags.size_tends.eventually (eventually_ge_atTop 1)] with N hn hs hr hN
  obtain ⟨s,hs'⟩ := hs
  have hp := zero_lt_one.trans_le hr
  refine (div_le_div_of_nonneg_right (mass_bound hA hB hC hr hn tr s hs') (by positivity)).trans ?_
  change D * H N ^ (7.93 : ℝ) / (H N)^8 ≤ _
  rw [mul_div_assoc, mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ hD.le
  refine le_trans (b := H N ^ (-(0.07 : ℝ))) ?_ (compare_root hr hN)
  rw [show -(0.07 : ℝ) = 7.93 - 8 by norm_num, Real.rpow_sub hp]
  norm_num

end TwoMarked.Power

#print axioms TwoMarked.Power.cubic
