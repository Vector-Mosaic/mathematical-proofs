import Synthesis
import MaskSelection
import ProjectionSelection
import TransferenceSelection
import NodeWeight
import DistinguishedTail
import FieldTailApply

/-! # The four ranges on the actual strict classes -/

noncomputable section
namespace TwoMarked.Mask
open Moving Exhaust Filter Topology Finset
open scoped Classical
variable {m : ℕ} [NeZero m] {u : Coverage.Quad m}

omit [NeZero m] in
theorem through_projection (hu : Witnessed u) :
    negligible (unitFamily u) Moving.count middle := by
  obtain ⟨q,_,_,_,hq,_,_,_,_,h⟩ := tests hu
  have ht : ∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q :=
    fun N x hx => (h N x hx).1
  let A := fun N => ((unitFamily u N).filter (middle N)).sigma (classes hq)
  have hsub : ∀ N, A N ⊆ allPairs hq (unitFamily u) N := by
    intro N a ha
    obtain ⟨ha,hb⟩ := mem_sigma.mp ha
    exact mem_sigma.mpr ⟨(mem_filter.mp ha).1,hb⟩
  obtain ⟨s⟩ := selection hq hu ht hsub (τ := 0.00000001) (by norm_num) (by norm_num)
  exact Selection.middle_negligible hq hu ht one_constant (by norm_num)
    (by norm_num : (0.00000001:ℝ) ≤ 0.00000001) s

theorem through_distinguished (hu : Witnessed u) :
    negligible (unitFamily u) weight marked := by
  obtain ⟨K,hK,hw⟩ := Division.weight_bound ClassBound.pointwise_bound
    (show 0 < (0.0001:ℝ) by norm_num)
  exact Distinguished.marked_negligible u hu hK
    (fun _ => by unfold Moving.weight; positivity) (hw m u hu)

omit [NeZero m] in
theorem through_flags (hu : Witnessed u) {K : ℝ} (hK : 559872 ≤ K)
    (hs : FlagSupports K) :
    negligible (unitFamily u) Moving.count Moving.short := by
  obtain ⟨q,_,_,_,hq,_,_,_,_,h⟩ := tests hu
  have ht : ∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q :=
    fun N x hx => (h N x hx).1
  obtain ⟨s⟩ := selection hq hu ht (A := allPairs hq (unitFamily u))
    (fun _ => Subset.rfl) (τ := 0.00000001) (by norm_num) (by norm_num)
  exact s.short (Eventually.of_forall (short_subset _ _)) ht hK one_constant
    (by norm_num) (by norm_num) hs

theorem ranges_of_flags (hu : Witnessed u) {K : ℝ} (hK : 559872 ≤ K)
    (hs : FlagSupports K) : WeightedRanges u :=
  ⟨through_flags hu hK hs, through_projection hu, through_distinguished hu,
    FieldTail.field_negligible m u hu⟩

end TwoMarked.Mask

#print axioms TwoMarked.Mask.through_projection
#print axioms TwoMarked.Mask.through_distinguished
#print axioms TwoMarked.Mask.ranges_of_flags
