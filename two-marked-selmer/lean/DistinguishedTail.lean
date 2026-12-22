import DistinguishedWeight

/-! The large nodal-prime estimate for arbitrary nonnegative per-label weights
with the indicated pointwise bound. All incidence, spacing, lift and 
discriminant-divisibility conditions have been discharged above. -/

open Filter Topology Finset TwoMarked.Exhaust TwoMarked.Moving
open scoped Classical
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 800000

def realHeight (N : ℕ) : ℝ := (N:ℝ)^((12:ℝ)⁻¹)

lemma realHeight_pow (N : ℕ) : (realHeight N)^12 = (N:ℝ) := by
  simpa [realHeight] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α:=ℝ) N)
    (by decide : 12 ≠ 0)

lemma realHeight_bound (N : ℕ) (h : 1 < realHeight N) :
    realHeight N ≤ 2*(Nat.nthRoot 12 N:ℝ) := by
  have hh : realHeight N < (Nat.nthRoot 12 N:ℝ)+1 := by
    by_contra! he
    have e := pow_le_pow_left₀ (by positivity) he 12
    rw [realHeight_pow] at e
    have e' : (Nat.nthRoot 12 N+1)^12 ≤ N := by exact_mod_cast e
    exact (Nat.lt_pow_nthRoot_add_one (by decide) N).not_ge e'
  have hn : 1 ≤ Nat.nthRoot 12 N := by
    by_contra! hn
    rw [show Nat.nthRoot 12 N = 0 by omega,Nat.cast_zero,zero_add] at hh
    exact h.not_ge hh.le
  have hc : 1 ≤ (Nat.nthRoot 12 N:ℝ) := by exact_mod_cast hn
  linarith

theorem Window.at_height {N m : ℕ} {u : Coverage.Quad m} {K : ℝ} {W : Label → ℝ}
    (hu : Witnessed u) (hk : 0 < K) (hw : WeightBound u N W K)
    (h : Window (realHeight N) (countM (realHeight N))) (hb : 288 < scale (realHeight N) lower) :
    total (unitFamily u) W marked N / (Nat.nthRoot 12 N:ℝ)^8 ≤
      (2^8 * 3 * logCost^8 * lead * K) * (realHeight N)^(-(0.011:ℝ)) := by
  have hp := zero_lt_one.trans h.h
  have hn := realHeight_bound N h.h
  have ht : 0 < (Nat.nthRoot 12 N:ℝ) := by linarith
  have := lead_pos
  have := logCost_pos
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_trans (h.weighted (realHeight_pow N) hb hu hk hw)
  calc
    _ ≤ 3*(logCost * (realHeight N)^(0.001:ℝ))^8 * (lead*K*(realHeight N)^(7.981:ℝ)) := by
      gcongr
      exact count_le h.h
    _ = (3*logCost^8*lead*K)*(realHeight N)^(-(0.011:ℝ))*(realHeight N)^8 := by
      rw [mul_pow,← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast (realHeight N) 8]
      have he : (realHeight N)^((0.001:ℝ)*(8:ℕ)) * (realHeight N)^(7.981:ℝ) =
          (realHeight N)^(-(0.011:ℝ)) * (realHeight N)^((8:ℕ):ℝ) := by
        rw [← Real.rpow_add hp,← Real.rpow_add hp]
        norm_num
      linear_combination (3*logCost^8*lead*K)*he
    _ ≤ (3*logCost^8*lead*K)*(realHeight N)^(-(0.011:ℝ))*(2*(Nat.nthRoot 12 N:ℝ))^8 := by
      gcongr
    _ = _ := by ring

/-- Section 9 combined with a pointwise bound. The asymptotic is over
ordered labels in the full fixed witnessed cylinder. -/
theorem marked_negligible {m : ℕ} [NeZero m] (u : Coverage.Quad m) (hu : Exhaust.Witnessed u)
    {W : Label → ℝ} {K : ℝ} (hk : 0 < K) (hn : ∀ x, 0 ≤ W x)
    (hw : ∀ᶠ N : ℕ in atTop, ∀ x ∈ Exhaust.unitFamily u N, ∀ p : ℕ,
      Moving.square N x p → ¬p ∣ (model x).c₄.natAbs →
      W x ≤ K * (N:ℝ)^(0.0001:ℝ) * ((N:ℝ)/(p:ℝ)^2)^(0.2785:ℝ)) :
    Moving.negligible (Exhaust.unitFamily u) W Moving.marked := by
  have hlim : Tendsto realHeight atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < (12:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n => scale (realHeight n) lower) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [lower] : 0 < lower/2-1)).comp hlim
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.011)).comp hlim).const_mul
    (2^8 * 3 * logCost^8 * lead * K)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (sum_nonneg (fun i _ => hn i)) (by positivity)
  · filter_upwards [hw,hlim.eventually (eventually_gt_atTop 1),
      hlim.eventually (eventually_ge_atTop (576*C)),hb.eventually (eventually_gt_atTop 288)]
      with N hwN hH hL hb'
    exact Window.at_height hu hk hwN (window_of_large hH hL) hb'

end TwoMarked.Distinguished

#print axioms TwoMarked.Distinguished.marked_negligible
