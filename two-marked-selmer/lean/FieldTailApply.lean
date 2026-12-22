import ClassBoundIdeal
import PackingPoints
import ClassBound
import FieldTailScales
import FieldTailCutoff
import FieldTailRoots
import DivisionNode
import UpperFieldWeight
import PackingLabels

/-! # Arithmetic of the large-index cutoff -/

noncomputable section
open NumberField Finset TwoMarked.ClassBound TwoMarked.Moving TwoMarked.Exhaust
open Filter Topology IntermediateField
open scoped Classical
namespace TwoMarked.FieldTail

theorem arithmetic (m : ℕ) [NeZero m] (u : Coverage.Quad m)
    (hu : Witnessed u) (hp : PointsBound) (hw : Pointwise) :
    ∃ A, 1 ≤ A ∧ ∀ᶠ N : ℕ in atTop,
      Estimates ((unitFamily u N).filter (field N)) A (Nat.nthRoot 12 N : ℝ) := by
  obtain ⟨M,hM,hm⟩ := Packing.fibre_bound hp
  obtain ⟨W,hW,hw'⟩ := UpperBound.short_weight
  obtain ⟨L,hL,hl⟩ := hw
  let A := M + W + L + discFactor + 1024
  have hAM : M ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) discFactor]
  have hAW : W ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) discFactor]
  have hAL : L ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) discFactor]
  have hAF : (discFactor:ℝ) ≤ A := by unfold A; linarith
  have hAT : 1024 ≤ A := by unfold A; linarith [Nat.cast_nonneg (α := ℝ) discFactor]
  refine ⟨A,hM.trans hAM,?_⟩
  filter_upwards [Frequency.root_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (3^84)] with N hn hN
  have sub : (unitFamily u N).filter (field N) ⊆ below Set.univ N := by
    rw [unitFamily,filter_cut]
    exact (filter_subset ..).trans (filter_subset ..)
  constructor
  · exact fun _ hx => carried_of_irreducible (Exhaust.irreducible hu (mem_filter.mp hx).1)
  · rintro x hx k ⟨z,hz,hgen⟩
    obtain ⟨p,⟨hp,hpN,hΔ⟩,hc,hpow⟩ := (mem_filter.mp hx).2
    have h3 : 3 < p := by
      by_contra! he
      exact (hN.trans_lt hpN).not_ge (Nat.pow_le_pow_left he _)
    have hn' := (mem_below.mp (sub hx)).2.2
    have hd := Division.node_bound k.degree ((Division.eval_short x z).trans hz)
      (adjoin_eq_top_iff.mpr hgen) hp h3 hc hΔ hn'
    exact (small_disc (k := k) (sub hx) hn hpow hd).trans (by gcongr)
  · intro x hx k h
    obtain ⟨z,hz,ht⟩ := integral_root h
    exact ⟨z,hz,ht,fun φ => (Division.root_size (sub hx) hn hz.1 φ).trans (by gcongr)⟩
  · intro x hx k h
    exact (hw' N x (sub hx) k.F k.degree h).trans (by unfold slack; gcongr)
  · intro x hx k h
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans
      ((hm N x (sub hx) k.F k.degree h).trans (by unfold slack; gcongr))
  · intro k
    have hd := zero_lt_one.trans_le (one_le_D k.F)
    exact (hl k.F k.degree).trans (by gcongr)

/-- The complete large-index estimate from order and ideal basis
reduction, with the integral-point estimate proved in PackingPoints. -/
theorem field_negligible (m : ℕ) [NeZero m] (u : Coverage.Quad m)
    (hu : Witnessed u) :
    negligible (unitFamily u) weight field :=
  negligible_of_estimates m u (dyadic ClassBound.Reduce.raw_bases) (arithmetic m u hu points_bound pointwise_bound)

end TwoMarked.FieldTail

#print axioms TwoMarked.FieldTail.field_negligible
