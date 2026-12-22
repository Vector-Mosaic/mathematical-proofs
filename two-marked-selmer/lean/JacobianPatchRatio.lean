import JacobianPatchCount
import ComparisonLabelSplit
import ComparisonLabel
/-! # The three local sieve ratios -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical TwoMarked.Comparison.PadicBox TwoMarked.Jacobian.PadicVolume
namespace TwoMarked.Jacobian.FinitePlace
open Orbit SectionAtlas Comparison Comparison.Tensor LocalLift Glue

namespace Sieve
variable {p : ℕ} [Fact p.Prime] (d : Sieve p)


theorem all_ratio (ht : ∀ z, d.test z) : d.Ratio 1 := by
  intro x _ j _
  simp [allowed,ht]

theorem root_ratio (hp : 101 ≤ p) (hs : d.L ⊆ splitCell p)
    (ht : ∀ z, d.test z ↔ z) : d.Ratio 4 := by
  intro x hx j hj
  obtain ⟨hn,i,hi,hu⟩ := split_branch hp (hs hx) d.h hj
  have he : d.allowed j x = {i} := by
    ext k
    simp only [allowed,Finset.mem_filter,Finset.mem_univ,true_and,ht,Finset.mem_singleton]
    exact ⟨hu k, fun h => h.symm ▸ hi⟩
  rw [he,Finset.card_singleton,hn]
  norm_num

theorem nonroot_ratio (hp : 101 ≤ p) (hs : d.L ⊆ splitCell p)
    (ht : ∀ z, d.test z ↔ ¬ z) : d.Ratio (4 / 3) := by
  intro x hx j hj
  obtain ⟨hn,i,hi,hu⟩ := split_branch hp (hs hx) d.h hj
  have he : d.allowed j x = Finset.univ.erase i := by
    ext k
    simp only [allowed,Finset.mem_filter,Finset.mem_univ,true_and,ht,Finset.mem_erase,and_true]
    exact not_congr ⟨hu k, fun h => h.symm ▸ hi⟩
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,hn]
  norm_num

end Sieve
end TwoMarked.Jacobian.FinitePlace
