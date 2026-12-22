import DescentMarked
import WitnessMarked
import WitnessIndex

/-! The strict kernel, specialized to the finite split test. -/

noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

namespace TwoMarked.Selmer.Descent

variable {x : Label} {p : ℕ} [Fact p.Prime]

theorem split_smooth (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :
    (model x).Δ ≠ 0 := fun he =>
  Witness.good_reduction hp (Or.inl hx) (by rw [he]; exact dvd_zero _)

theorem markIndependent (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p)
    (h₁ : (curve x).toAffine.Nonsingular (x.2.2.1 : ℚ) 0)
    (h₂ : (curve x).toAffine.Nonsingular (x.2.2.2 : ℚ) 0) :
    Independent (Padic p) (x := x) (.some _ _ h₁) (.some _ _ h₂) := by
  obtain ⟨_,_,hi⟩ := Witness.marked_coords hp hx
  exact hi

theorem local_four (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :
    Nat.card (Mod2 (Local (Padic p) x)) = 4 := by
  obtain ⟨hf,hc⟩ := Witness.mod2_local hp hx
  let : Finite (Mod2 (Local (Padic p) x)) := hf
  obtain ⟨P,Q,hi⟩ := Witness.marked hp hx
  exact (marks_bij (split_smooth hp hx) (padic x p) hc P Q hi).2

theorem split_order (hp : 101 ≤ p) (hx : Frequency.residue p x ∈ Witness.splitGood p) :
    let hΔ := split_smooth hp hx
    let k := Nat.card (strict hΔ (padic x p))
    Function.Surjective (localize (Padic p) hΔ (padic x p)) ∧
      0 < k ∧ order x = 4*k ∧ 16 + order x = 20 + 4*(k-1) := by
  obtain ⟨hf,hc⟩ := Witness.mod2_local hp hx
  let : Finite (Mod2 (Local (Padic p) x)) := hf
  obtain ⟨P,Q,hi⟩ := Witness.marked hp hx
  exact strict_order (split_smooth hp hx) (padic x p) hc P Q hi

end TwoMarked.Selmer.Descent

#print axioms TwoMarked.Selmer.Descent.local_four
#print axioms TwoMarked.Selmer.Descent.split_order
