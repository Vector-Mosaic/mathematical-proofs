import PowerSelect
import PowerProjection
import PowerAssemble
import PowerSmall
import PowerCubic
import PowerDistinguished
import PowerFlags
import PowerRealStatement

/-! # A positive power saving through every prime range -/

noncomputable section
namespace TwoMarked.Power
open Moving Exhaust Filter Topology Finset
open scoped Classical
variable {m : ℕ} [NeZero m] {u : Coverage.Quad m}

omit [NeZero m] in
theorem through_projection (hu : Witnessed u) :
    bounded u Moving.count Moving.middle := by
  obtain ⟨q,_,_,_,hq,_,_,_,_,h⟩ := tests hu
  have ht : ∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q :=
    fun N x hx => (h N x hx).1
  let A := fun N => ((unitFamily u N).filter (Moving.middle N)).sigma (classes hq)
  have hsub : ∀ N, A N ⊆ allPairs hq (unitFamily u) N := by
    intro N a ha
    obtain ⟨ha,hb⟩ := mem_sigma.mp ha
    exact mem_sigma.mpr ⟨(mem_filter.mp ha).1,hb⟩
  obtain ⟨s,hs⟩ := choose hq hu ht hsub
  exact middle hq hu ht Mask.one_constant s hs

omit [NeZero m] in
theorem through_flags (hu : Witnessed u) {K : ℝ} (hK : 559872 ≤ K)
    (hs : FlagSupports K) :
    bounded u Moving.count Moving.short := by
  obtain ⟨q,_,_,_,hq,_,_,_,_,h⟩ := tests hu
  have ht : ∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q :=
    fun N x hx => (h N x hx).1
  obtain ⟨s,hc⟩ := choose hq hu ht (A := allPairs hq (unitFamily u)) (fun _ => Subset.rfl)
  exact short s hc (Eventually.of_forall (short_subset _ _)) ht hK Mask.one_constant hs

theorem witness_of_flags {K : ℝ} (hK : 559872 ≤ K) (hs : FlagSupports K) : WitnessSaving := by
  intro m hm u hu b hb
  exact combine_small (combine hu minor (through_flags hu hK hs)
    (through_projection hu) (marked hu) (cubic hu)) (small hu b hb)

end TwoMarked.Power

#print axioms TwoMarked.Power.witness_of_flags
