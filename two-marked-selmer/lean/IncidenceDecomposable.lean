import IncidenceDecomposableHigh
import IncidenceDecomposableLow

/-!
# Decomposable vectors in the kernel of an integral flattening

Counting is over distinct matrices, not choices of kernel vector.
The necessary cofactor equations descend from any characteristic-zero
extension to the integers, so the constant is independent of the field.
-/

namespace TwoMarked.Incidence

open Finset Bidegree Decomposable
open scoped Classical

noncomputable def decomposableConstant : ℕ :=
  384*3^12 + ((343*3)^4 + 4*343*testPoly.totalDegree*3^11)

/-- Uniform integral count for the two-differing-slots obstruction. -/
theorem decomposable_count {K : Type} [Field K] [CharZero K] {r : ℕ} (hr : 1 ≤ r)
    (S : Finset (Matrix (Fin 4) (Fin 4) ℤ))
    (hS : ∀ A ∈ S, (∀ i j, |A i j| ≤ (r:ℤ)) ∧ Decomposable K A) :
    S.card ≤ decomposableConstant * r^13 := by
  let T := S.filter (fun A => ¬ Low A)
  have h₀ := low_count hr (S.filter Low) (by
    intro A hA
    obtain ⟨hA,ha⟩ := mem_filter.mp hA
    exact ⟨(hS A hA).1,ha⟩)
  have h₁ := short_count hr (T.filter (Short r)) (by
    intro A hA
    obtain ⟨hA,ha⟩ := mem_filter.mp hA
    exact ⟨(hS A (mem_filter.mp hA).1).1,ha⟩)
  have h₂ := long_count (K:=K) hr (T.filter (fun A => ¬ Short r A)) (by
    intro A hA
    obtain ⟨hA,ha⟩ := mem_filter.mp hA
    obtain ⟨hA,hl⟩ := mem_filter.mp hA
    obtain ⟨hb,hd⟩ := hS A hA
    exact ⟨hb,hd,(short_or_long hd hl).resolve_left ha⟩)
  have h := Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)
  rw [card_filter_add_card_filter_not,card_filter_add_card_filter_not,← add_mul,← add_mul] at h
  exact h

end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.decomposable_count
