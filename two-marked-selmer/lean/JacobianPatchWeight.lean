import JacobianPadicPatch

/-! # Matching the packet support with the arithmetic weight -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical TwoMarked.Comparison.PadicBox TwoMarked.Jacobian.PadicVolume
namespace TwoMarked.Jacobian.FinitePlace
open Orbit SectionAtlas Comparison Comparison.Tensor LocalLift Glue

namespace Sieve
variable {p : ℕ} [Fact p.Prime] (d : Sieve p)

theorem matrix_entry (w : Slots → ℤ_[p]) :
    pack.symm (PadicVolume.inclusion p Col (w ∘ pos)) = padicMatrix w := by
  ext i j
  rw [unpack_apply,PadicVolume.inclusion,Function.comp_apply,Equiv.apply_symm_apply]
  rfl

theorem mem_cell (u : d.D.Piece) (w : Slots → ℤ_[p]) :
    w ∈ d.cell u ↔ d.D.selected u (padicMatrix w) ∧ w ∈ d.mask ∧
      d.test (LocalLift.HasRoot (padicMatrix w)) := by
  rw [cell,mem_preimage,Packet.saturation,mem_ofPred_eq,matrix_entry]
  constructor
  · rintro ⟨_,a,ha,g,hg⟩
    have he : readLabel (padicMatrix w) = a :=
      (congrArg readLabel hg.symm).trans ((d.h.sound _ _ ha.1).read_smul u.2 g)
    refine ⟨?_,?_,?_⟩
    · rw [SectionAtlas.Family.selected,he]
      exact ⟨ha.1,g,hg⟩
    · rw [mask,mem_preimage,Function.comp_apply,he]
      exact ha.2.1
    · rw [← hg,Mask.root_smul]
      exact ha.2.2
  · rintro ⟨⟨ha,g,hg⟩,hm,ht⟩
    refine ⟨integral_padicMatrix w,_,⟨ha,hm,?_⟩,g,hg⟩
    exact (congrArg d.test ((propext (Mask.root_smul _ _)).symm.trans
      (congrArg LocalLift.HasRoot hg))).mpr ht

theorem selected_soluble {u : d.D.Piece} {B : Mat ℚ_[p]} (hs : d.D.selected u B) :
    Soluble B := by
  obtain ⟨ha,g,he⟩ := hs
  exact he ▸ (Mask.soluble_smul _ _).mpr ((d.h.sound _ _ ha).soluble u.2)

theorem selected_regular {u : d.D.Piece} {w : Slots → ℤ_[p]}
    (hs : d.D.selected u (padicMatrix w)) : LocalLift.regular w := by
  obtain ⟨ha,g,he⟩ := hs
  change QuarticGap.disc (QuarticGap.quarticOf (padicMatrix w) 0) ≠ 0
  conv_lhs => rw [← he,← QuarticGap.disc_smul]
  exact (d.h.sound _ _ ha).disc_ne _ _

theorem selected_label {u : d.D.Piece} {B : Mat ℚ_[p]} (hs : d.D.selected u B) :
    Good (readLabel B) ∧ ∀ i, ‖readLabel B i‖ ≤ 1 := by
  have hm : readLabel B ∈ ⋃ j, d.D.region j := mem_iUnion.mpr ⟨u.1,hs.1⟩
  rw [d.h.union] at hm
  exact hm

theorem weight_cell {u : d.D.Piece} {w : Slots → ℤ_[p]} (hw : w ∈ d.cell u) :
    d.weight w = 1 / ((d.Q u).ncard : ℝ) := by
  obtain ⟨hs,hm,ht⟩ := (d.mem_cell u w).mp hw
  rw [weight,finiteWeight,ite_eq_left ⟨d.selected_regular hs,hm,d.selected_soluble hs,ht⟩]
  obtain ⟨_,a,ha,g,hg⟩ := (show w ∈ d.cell u from hw)
  rw [matrix_entry] at hg
  rw [← hg,← d.eq_choices ha]
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,← Nat.card_congr (choices_translate g _)]

theorem unique (w : Slots → ℤ_[p]) :
    (∀ i, w ∉ d.atlas.tensors i) ∨
      ∃ i, w ∈ d.atlas.tensors i ∧ ∀ j, w ∈ d.atlas.tensors j → j = i := by
  by_cases h : ∃ i, w ∈ d.atlas.tensors i
  · obtain ⟨i,hi⟩ := h
    refine Or.inr ⟨i,hi,?_⟩
    have hs := ((d.mem_cell (d.number i) w).mp hi).1
    have hu := d.h.toPartitions.unique (d.selected_label hs) (d.selected_soluble hs)
    intro j hj
    exact d.number.injective (hu.unique ((d.mem_cell _ w).mp hj).1 hs)
  · exact Or.inl (not_exists.mp h)

theorem weight_off {w : Slots → ℤ_[p]} (hg : Good (readLabel (padicMatrix w)))
    (ho : ∀ i, w ∉ d.atlas.tensors i) : d.weight w = 0 := by
  rw [weight,finiteWeight]
  refine ite_eq_right ?_
  rintro ⟨_,hm,hs,ht⟩
  have hU : ∀ i, ‖readLabel (padicMatrix w) i‖ ≤ 1 := by
    obtain ⟨a,_,he⟩ := hm
    change includeLabel p a = readLabel (padicMatrix w) at he
    rw [← he]
    exact fun i => (a i).norm_le_one
  obtain ⟨u,hu,_⟩ := d.h.toPartitions.unique ⟨hg,hU⟩ hs
  obtain ⟨i,rfl⟩ := d.number.surjective u
  exact ho i ((d.mem_cell _ w).mpr ⟨hu,hm,ht⟩)

end Sieve
end TwoMarked.Jacobian.FinitePlace
