module

public import PrimeTwists.LevelPairs

@[expose] public section

/-!
# From one tangent to every orientation

No transport along a negative tangent is assumed. We take the
isogeny on the opposite representatives and change both bases.
Unordered lifting then gives the required class at the original place.
-/

noncomputable section
namespace PrimeTwists
open scoped Classical WeierstrassCurve OrderTate
open Orientations CMWindow

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
  {n : ℕ} {δ d : ℤ} {M : ReductionModel n δ s}

namespace Unordered.AtLevel
variable {Y : ClassPoint B δ d} {ε : ℤˣ} {H : Type} [CommGroup H] {D : Prescription GQ H}
    (W : CMWindow n δ ε p D) (b : TangentBasis p s.field) (m : Shell D)
    (U : Unordered M m.val) (β : Labels (Level.width n))
    (A : U.AtLevel (W.fund m) (U.target W b m β) Y)

def orbit (i : Y.J) : M.Orbits m.val := ((U.choice W b m β A).index i).val

theorem orbit_spec (i : Y.J) :
    U.q (W.fund m) (A.orbit W b m U β i) = (A.classes i).val :=
  (U.choice W b m β A).index_spec i

theorem orbit_tangent (i : Y.J) :
    (M.read (W.fund m) (A.orbit W b m U β i)).1 = (W.decode b m.property.1 β).1 := by
  rw [← M.read_orbit W b m]
  exact congrArg (fun u => (W.decode b m.property.1 u).1) ((U.choice W b m β A).index i).property

theorem both (i : Y.J) (j : ↥δ.natAbs.primeFactors) :
    Nonempty (M.MatrixWitness (A.orbit W b m U β i) (A.orbit W b m U β A.base) j (Y.degree i)) := by
  by_cases ht : U.positive W b m β
  · exact ⟨A.isogeny i _ _ (A.orbit_spec W b m U β i) (A.orbit_spec W b m U β A.base)
      ((A.orbit_tangent W b m U β i).trans ht) ((A.orbit_tangent W b m U β A.base).trans ht) j⟩
  · have hh (i : Y.J) : U.q (W.fund m) (M.opposite (A.orbit W b m U β i)) = (A.classes i).val :=
      (U.q_opposite _ _).trans (A.orbit_spec W b m U β i)
    have hh' (i : Y.J) : (M.read (W.fund m) (M.opposite (A.orbit W b m U β i))).1 = U.t := by
      rw [M.read_opposite, A.orbit_tangent, U.negative W b m β ht, neg_neg]
    have h := (A.isogeny i _ _ (hh i) (hh A.base) (hh' i) (hh' A.base) j).opposite
    rw [M.opposite_sq, M.opposite_sq] at h
    exact ⟨h⟩

def oriented : OrientedCM s (M.shell W b m) β Y where
  C := U.choice W b m β A
  i₀ := A.base
  transport i j := (A.both W b m U β i j).some.transport (W:=W) (b:=b) (m:=m)
  hred i := A.specialize _ _ (A.orbit_spec W b m U β i)

end Unordered.AtLevel

#print axioms Unordered.AtLevel.both
#print axioms Unordered.AtLevel.oriented
end PrimeTwists
