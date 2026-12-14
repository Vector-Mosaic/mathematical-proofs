import ECData

/-!
# Specializing the CM lifting theorem

The geometric isogeny acts on actual torsion points in the prescribed
bases. The resulting linear map simultaneously intertwines every
integral CM action and scales the common alternating form.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Matrix Orientations
open scoped Classical WeierstrassCurve NumberField

variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime] {s : Fibre B p}
    {P : FibreList n s} {F : Domain} {ρ : 𝓞 F.K →+* s.field}
    {X : Packet n F → Tate.Points B.model}

namespace Data
variable (L : Data P)

def typed {i : P.I} (f : Action P F ρ i) : Typed L.special F ρ i := f

set_option maxHeartbeats 1000000 in
theorem compare {i j : P.I} (f : Action P F ρ i) (g : Action P F ρ j)
    {k : ℕ} (h : Related f g k) (r : ℕ) [Fact r.Prime] (hr : ¬ r ∣ 2*n*p) :
    PairingMap (L.typed f) (L.typed g) r hr k := by
  obtain ⟨φ,rfl,hφ⟩ := h
  let C := L.chart r hr
  refine ⟨transport (C.e i) (C.e j) φ, fun z v => ?_, ?_⟩
  · exact transport_intertwines (C.action i) (C.action j) φ (f.val z).val
      (g.val z).val (hφ z) v
  · exact transport_form (residue_unit s hr) C.hu (C.normal i) (C.normal j) φ

set_option maxHeartbeats 1000000 in
def classification (H : Lifting P F ρ X) :
    Classification L.special F ρ X where
  lab := H.lab
  onto := H.onto
  index := H.index
  conjugate := H.same
  image := H.specializes
  isogeny := by
    intro I h h' i j f g he hi hj r pr hr _
    exact L.compare f g (H.ideal I h h' i j f g he hi hj) r hr

end Data

#print axioms Data.compare
#print axioms Data.classification
end PrimeTwists.Elliptic
