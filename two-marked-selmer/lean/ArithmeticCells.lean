import DescentIndex
import WitnessGlobal
import Moving

/-! # Arithmetic quantities and assembled reduction -/

noncomputable section
open Filter Topology Finset
open TwoMarked.Coverage TwoMarked.Exhaust
open scoped Classical
namespace TwoMarked

namespace Exhaust
variable {m : ℕ} {u : Quad m}

theorem tests (hu : Witnessed u) :
    ∃ q ℓ : ℕ, ∃ hq : Fact q.Prime, ∃ hℓ : Fact ℓ.Prime,
    101 ≤ q ∧ 101 ≤ ℓ ∧ q ≠ ℓ ∧ q ∣ m ∧ ℓ ∣ m ∧
    ∀ N, ∀ x ∈ unitFamily u N,
      red q x ∈ @Witness.splitGood q hq ∧ red ℓ x ∈ @Witness.irredGood ℓ hℓ := by
  obtain ⟨q,ℓ,hq,hℓ,h₁,h₂,hne,hd,he,ha,hb⟩ := hu
  rw [testA,dite_eq_left hq] at ha
  rw [testB,dite_eq_left hℓ] at hb
  refine ⟨q,ℓ,⟨hq⟩,⟨hℓ⟩,h₁,h₂,hne,hd,he,?_⟩
  intro N x hx
  have hm := (mem_below.mp hx).1
  change red m x ∈ ({u} : Finset (Quad m)) at hm
  rw [mem_singleton] at hm
  rw [← hm] at ha hb
  rw [show project q (red m x) = red q x from project_int hd _ _ _ _] at ha
  rw [show project ℓ (red m x) = red ℓ x from project_int he _ _ _ _] at hb
  exact ⟨ha,hb⟩

theorem irreducible (hu : Witnessed u) {N : ℕ} {x : Label} (hx : x ∈ unitFamily u N) :
    ¬UpperBound.Reducible x := by
  obtain ⟨_,ℓ,_,_,_,hℓ,_,_,_,h⟩ := tests hu
  exact Witness.irred_rational hℓ (h _ _ hx).2

theorem nonnegative (hu : Witnessed u) (N : ℕ) (x : Label) (hx : x ∈ unitFamily u N) :
    0 ≤ strict Selmer.order x := by
  obtain ⟨q,_,_,_,hq,_,_,_,_,h⟩ := tests hu
  have hs := (Selmer.Descent.split_order hq (h N x hx).1).2
  have he : (4:ℝ) ≤ Selmer.order x := by
    exact_mod_cast (show 4 ≤ Selmer.order x by rw [hs.2.1]; exact Nat.le_mul_of_pos_right _ hs.1)
  unfold strict
  linarith

end Exhaust


end TwoMarked
