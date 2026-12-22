import FieldTailLabels
import ClassBoundLattice

/-!
# The large-index cutoff on witnessed congruence classes

The deliberately relaxed exponent 7.93 on H leaves room for the
number of scale bins, both factors H^(1/100) in the label count and
the use of a linear class number bound for the multiplicity.
-/

noncomputable section
open NumberField Finset TwoMarked.ClassBound TwoMarked.Moving TwoMarked.Exhaust
open Filter Topology
open scoped Classical
namespace TwoMarked.FieldTail

theorem mass_bound {T : Finset Label} {A B C H : ℝ} (hA : 1 ≤ A) (hB : 0 < B)
    (hC : 0 < C) (hH : 1 ≤ H) (ht : Estimates T A H)
    (tr : TraceBound B) (s : Scales C H) (hs : Admits A H s) :
    ∑ x ∈ T, weight x ≤ (3^14 * B * A^6 * C^10) * H ^ (7.93:ℝ) := by
  have ha := lt_of_lt_of_le zero_lt_one hA
  have hh := lt_of_lt_of_le zero_lt_one hH
  obtain ⟨S,hS,sep,cov⟩ := field_cover T ht.covers
  have hu (k : Cubic) (hk : k ∈ S) : D k.F ≤ A * H^5 := by
    obtain ⟨x,hx,h⟩ := hS k hk
    exact ht.disc x hx k h
  have hm := weighted_moment s hC hh hs S hu sep
  let L := 3*B*A^6 * H ^ (4 + 2*slack + 1.4:ℝ)
  calc
    _ ≤ ∑ k ∈ S, ∑ x ∈ T with carries x k, weight x :=
      sum_cover T S carries weight (fun _ => by unfold weight; positivity) cov
    _ ≤ ∑ k ∈ S, L * ((h₂ k.F : ℝ) * D k.F ^ (-1/2:ℝ)) :=
      sum_le_sum fun k hk => ht.one_field hA hH hB tr k (hu k hk)
    _ = L * ∑ k ∈ S, (h₂ k.F : ℝ) * D k.F ^ (-1/2:ℝ) := (mul_sum ..).symm
    _ ≤ L * (3^13 * C^10 * H ^ (5/2 + slack : ℝ)) :=
      mul_le_mul_of_nonneg_left hm (by unfold L; positivity)
    _ = _ := by
      unfold L
      rw [show (7.93:ℝ) = (4+2*slack+1.4)+(5/2+slack) by unfold slack; norm_num,
        Real.rpow_add hh (4+2*slack+1.4) (5/2+slack)]
      ring

/-- Reduced basis geometry for arbitrary cubic fields, independent
of the collection of labels and of the Selmer estimate. -/
def BasisEstimate : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ H : ℝ in atTop, ∃ s : Scales C H, Admits A H s

theorem negligible_of_estimates (m : ℕ) [NeZero m] (u : Coverage.Quad m)
    (bases : BasisEstimate)
    (arithmetic : ∃ A, 1 ≤ A ∧ ∀ᶠ N : ℕ in atTop,
      Estimates ((unitFamily u N).filter (field N)) A (Nat.nthRoot 12 N : ℝ)) :
    negligible (unitFamily u) weight field := by
  obtain ⟨A,hA,h⟩ := arithmetic
  obtain ⟨B,hB,tr⟩ := trace_zero_count
  obtain ⟨C,hC,hs⟩ := bases A hA
  let H (N : ℕ) := (Nat.nthRoot 12 N : ℝ)
  have hlim : Tendsto H atTop atTop := tendsto_natCast_atTop_atTop.comp Frequency.root_atTop
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.07)).comp hlim).const_mul
    (3^14 * B * A^6 * C^10)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (sum_nonneg
      (fun _ _ => by unfold weight; positivity)) (by positivity)
  · filter_upwards [h,hlim.eventually hs,hlim.eventually (eventually_ge_atTop 1)]
      with N hn hg hu
    obtain ⟨s,hs'⟩ := hg
    have hp := lt_of_lt_of_le zero_lt_one hu
    refine (div_le_div_of_nonneg_right (mass_bound hA hB hC hu hn tr s hs') (by positivity)).trans ?_
    change _ / (H N)^8 ≤ 3^14 * B * A^6 * C^10 * H N ^ (-(0.07:ℝ))
    rw [mul_div_assoc,show -(0.07:ℝ) = 7.93 - 8 by norm_num,Real.rpow_sub hp]
    norm_num [H]

end TwoMarked.FieldTail

#print axioms TwoMarked.FieldTail.negligible_of_estimates
