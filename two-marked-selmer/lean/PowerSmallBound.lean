import CorollaryShort
import SieveResidueInputs
import MaskUniform
import PowerSaving

/-! # The uniform estimate for a moving prime cutoff

The cylinder is fixed throughout. The short-prime cost is uniform in the
finite mask, so the mask index may equal the height. The missed mass is
charged only once, before summing the local residue estimates.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace TwoMarked.Power
open Coverage Exhaust Comparison Mask

variable {m : ℕ} [NeZero m] {u : Quad m}

theorem small_residue (u : Quad m) {q : ℕ} {P : ℕ → ℕ} {K : ℝ}
    (A : ∀ k N, Shapes q (P k) (unitFamily u N) (orbitScale K N))
    (hk : 1 ≤ K) (hp : ∀ k, 0 < P k) (τ : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N in atTop,
      badMean (unitFamily u) 84 P (windows q P) N N ≤
        (((A N N).discard τ N).card:ℝ)/(unitFamily u N).card +
        L * (1 / (P N:ℝ) + (N:ℝ)^(3/(84:ℝ) - 1/24)) := by
  obtain ⟨L,hL,h⟩ := residue_bound u A hk
  refine ⟨L+1, by positivity, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with N hn hN
  let w := fun i n => mainBody (A i n).B
  refine (badMean_union (unitFamily u) P (windows q P) w N N (by decide : 0 < 84)
    (fun x _ o _ => mainBody_bounds _ x o)).trans (add_le_add ?_ ?_)
  · have he : remainderMean (unitFamily u) 84 (windows q P) w N N =
        (∑ a ∈ group q (P N) (unitFamily u N), loss q (P N) N (A N N).B a) /
          ((unitFamily u N).card:ℝ) := by
      rw [group,sum_sigma]
      rfl
    rw [he]
    exact div_le_div_of_nonneg_right ((A N N).loss_bounds τ N).2 (by positivity)
  · have hc := cost_sum (hp N) (by decide : 0 < 84) hN
    rw [Nat.cast_ofNat] at hc
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (show 0 ≤ L+1 by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum (fun p h' => (hn N p ((mem_short (by decide : 0 < 84)).mp h').1).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by unfold costBound; positivity)

theorem small_discrepancy :
    Saves (fun N => (N:ℝ)^(3/(84:ℝ) - 1/24)) := by
  refine ⟨1/14,1,by norm_num,zero_lt_one,Eventually.of_forall fun N => ?_⟩
  rw [Flags.size,one_mul,← Real.rpow_mul (by positivity)]
  norm_num

omit [NeZero m] in
/-- Choose the strict prime once for the entire witnessed cylinder.
No lower bound on N relative to that prime enters the inequality. -/
theorem small_point (hu : Witnessed u) :
    ∃ q : ℕ, ∀ (P : ℕ → ℕ) (N Y : ℕ), 17 ≤ P N → P N ≤ Y →
      avg (unitFamily u N) (Corollary.shortWeight (Y,N)) ≤
        20 * ((((unitFamily u N).filter (Window.Small Y 84 N)).card:ℝ) /
          (unitFamily u N).card) + 4 * badMean (unitFamily u) 84 P (windows q P) N N := by
  obtain ⟨q,_,_,_,hq,_,_,_,_,ht⟩ := tests hu
  refine ⟨q,fun P N Y hP hY => ?_⟩
  have h := sum_le_sum (s := unitFamily u N) (fun x hx =>
    Corollary.short_point (N := N) hY (W q (P N) x) (strict_sound hu hP hx)
      (strict_size hq (ht N x hx).1 (eligible hu hx)))
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_sum] at h
  rw [badMean,avg,avg,← mul_div_assoc,← mul_div_assoc,← add_div,mul_comm (20:ℝ)]
  exact div_le_div_of_nonneg_right h (by positivity)

end TwoMarked.Power

#print axioms TwoMarked.Power.small_point
#print axioms TwoMarked.Power.small_residue
#print axioms TwoMarked.Power.small_discrepancy
