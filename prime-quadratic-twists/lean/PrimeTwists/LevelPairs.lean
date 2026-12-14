module

public import PrimeTwists.Unordered
public import PrimeTwists.OrbitTransport

@[expose] public section

/-!
# Fixing the place, including the opposite tangent

The source of the lifting correspondence remembers the scalar of the
half-generator on each cyclic subgroup. A label on the opposite tangent
uses the complementary scalar at every level prime. The underlying
reduction place and the individual class images stay fixed.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve OrderTate
open Orientations CMWindow

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
  {n : ℕ} {δ d : ℤ} {M : ReductionModel n δ s}

namespace Unordered

/-- All classes at one level ideal for the originally selected tangent.
The matrices represent the ideal isogenies in the fixed torsion bases. -/
structure AtLevel {k : ℕ} (U : Unordered M k) (F : Fundamental δ k)
    (l : Level.Values n) (Y : ClassPoint B δ d) where
  base : Y.J
  classes : Y.J ≃ {a : U.Pairs // U.level a = l}
  specialize : ∀ i o, U.q F o = (classes i).val →
    (M.point o.1).val = s.red (Y.f i)
  isogeny : ∀ i o o', U.q F o = (classes i).val → U.q F o' = (classes base).val →
    (M.read F o).1 = U.t → (M.read F o').1 = U.t →
    ∀ j, M.MatrixWitness o o' j (Y.degree i)

variable {ε : ℤˣ} {H : Type} [CommGroup H] {D : Prescription GQ H}
    (W : CMWindow n δ ε p D) (b : TangentBasis p s.field) (m : Shell D)
    (U : Unordered M m.val) (β : Labels (Level.width n))

def positive : Prop := (W.decode b m.property.1 β).1 = U.t

theorem negative (h : ¬ U.positive W b m β) :
    (W.decode b m.property.1 β).1 = -U.t :=
  (eq_or_eq_neg_of_sq_eq_sq _ _ ((W.tangent_root b m.property.1 β).trans U.root.symm)).resolve_left h

def target : Level.Values n :=
  if U.positive W b m β then (W.decode b m.property.1 β).2 else 1 - (W.decode b m.property.1 β).2

theorem satisfies : Level.Satisfies n (c δ m.val) (U.target W b m β) := by
  have h := W.level_roots b m.property.1 β
  unfold target
  split
  · exact h
  · exact Level.complement _ _ _ h

def orientation (a : U.Pairs) : Level.Values n :=
  if U.positive W b m β then U.level a else 1 - U.level a

theorem orientation_eq (a : U.Pairs) :
    U.level a = U.target W b m β ↔
      U.orientation W b m β a = (W.decode b m.property.1 β).2 := by
  unfold orientation target
  split
  · rfl
  · constructor <;> intro h
    · rw [h, sub_sub_cancel]
    · rw [← h, sub_sub_cancel]

theorem compatible (o : M.Orbits m.val)
    (h : (M.read (W.fund m) o).1 = (W.decode b m.property.1 β).1) :
    U.orientation W b m β (U.q (W.fund m) o) = (M.read (W.fund m) o).2 := by
  unfold orientation
  split
  · rename_i hp
    exact U.level_of_positive _ o (h.trans hp)
  · rename_i hp
    exact U.level_of_negative _ o (h.trans (U.negative W b m β hp))

/-- Any initial presentation can be recovered at its own tangent.
Surjectivity is only needed on CM pairs, before imposing labels. -/
theorem seed_label (a : U.Pairs) :
    ∃ u : Labels (Level.width n), U.positive W b m u ∧ U.target W b m u = U.level a := by
  obtain ⟨o,ho⟩ := U.q_onto (W.fund m) a
  have hsq : (M.read (W.fund m) o).1 ^ 2 = U.t ^ 2 := by
    rw [← M.read_orbit W b m o, W.tangent_root, U.root]
  obtain ⟨x,hx,ht⟩ : ∃ x, U.q (W.fund m) x = a ∧ (M.read (W.fund m) x).1 = U.t := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
    · exact ⟨o,ho,h⟩
    · exact ⟨M.opposite o,(U.q_opposite _ _).trans ho,by rw [M.read_opposite,h,neg_neg]⟩
  let u := (M.shell W b m).data.tag x
  have hu : U.positive W b m u := by
    unfold positive u
    rw [M.read_orbit]
    exact ht
  refine ⟨u,hu,?_⟩
  rw [target, ite_eq_left hu, show W.decode b m.property.1 u = _ from M.read_orbit W b m x,
    ← U.level_of_positive _ x ht, hx]

variable {Y : ClassPoint B δ d} (A : U.AtLevel (W.fund m) (U.target W b m β) Y)

/-- Insert the full level and tangent decoder into the orbit count. -/
def choice : (M.shell W b m).data.CMChoice β Y.J where
  ℓ := p
  F := s.field
  δ := ((1 - 4 * c δ m.val : ℤ) : ZMod p)
  inert := W.nonsquare m.property.1
  L := Level.Values n
  decode := W.decode b m.property.1
  injective := W.decode_injective b m.property.1
  roots := W.tangent_root b m.property.1
  Y := U.Pairs
  q := U.q (W.fund m)
  conj := M.opposite
  lifts := U.q_onto _
  pairs := U.q_eq _
  opposite := fun (x : M.Orbits m.val) => by
    rw [M.read_orbit W b m (M.opposite x), M.read_orbit W b m x, M.read_opposite]
  level := U.orientation W b m β
  compatible := by
    intro (x : M.Orbits m.val) hx
    rw [M.read_orbit W b m x] at hx ⊢
    exact U.compatible _ _ _ _ x hx
  classes := A.classes.trans (Equiv.subtypeEquivRight (U.orientation_eq W b m β))

end Unordered
#print axioms Unordered.choice
#print axioms Unordered.seed_label
end PrimeTwists
