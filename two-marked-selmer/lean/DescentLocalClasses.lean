import DescentLocalOrbit
import LocalLiftInjective

/-! # Local rational orbits are point classes modulo doubling -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open Orbit
variable {F : Type} [Field F] [CharZero F] {a b r s : F}
    (hd : (E a b r s).Δ ≠ 0) (hm : r + 2*s ≠ 0)
    (repr : ∀ P : (E a b r s).toAffine.Point, ∃ B, Represents P B)

def solubleClassesEquiv : PointClasses a b r s ≃ SolubleClasses a b r s :=
  quotientToSoluble repr hd hm (fun hb hc => same_class_iff hd hm hb hc)

theorem solubleClassesEquiv_apply {P : (E a b r s).toAffine.Point} {B : Mat F}
    (hB : Represents P B) :
    (solubleClassesEquiv hd hm repr (QuotientAddGroup.mk P)).val = Quotient.mk _ B := by
  change Quotient.mk _ (repr P).choose = _
  rw [Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  exact Obstruction.same_representative hd hm hB (repr P).choose_spec

include hd hm repr in
theorem solubleClasses_card : Nat.card (SolubleClasses a b r s) = Nat.card (PointClasses a b r s) :=
  Nat.card_congr (solubleClassesEquiv hd hm repr).symm

end TwoMarked.LocalLift
#print axioms TwoMarked.LocalLift.solubleClasses_card
#print axioms TwoMarked.LocalLift.solubleClassesEquiv_apply
