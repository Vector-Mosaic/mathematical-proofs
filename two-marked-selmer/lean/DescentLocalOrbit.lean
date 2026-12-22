import LocalLiftOrbit
import UpperLocal

/-! # Passing to soluble orbits and the local quotient by doubling -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open Orbit
variable {F : Type} [Field F] {a b r s : F}

/-- Classes of tensors at a specified label over the field F. -/
abbrev SolubleClasses (a b r s : F) :=
  {q : Quotient (MulAction.orbitRel (Orbit.G F) (Orbit.Mat F)) //
    ∃ B : Orbit.Mat F, Quotient.mk _ B = q ∧ Orbit.label B = (a,b,r,s) ∧ Soluble B}

abbrev PointClasses (a b r s : F) :=
  (E a b r s).toAffine.Point ⧸
    (nsmulAddMonoidHom (α := (E a b r s).toAffine.Point) 2).range

lemma pointClasses_eq (P Q : (E a b r s).toAffine.Point) :
    (QuotientAddGroup.mk P : PointClasses a b r s) = QuotientAddGroup.mk Q ↔
      IsDouble (P - Q) := by
  let D := (nsmulAddMonoidHom (α := (E a b r s).toAffine.Point) 2).range
  change QuotientAddGroup.mk' D P = QuotientAddGroup.mk' D Q ↔ _
  rw [← sub_eq_zero,← map_sub,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,
    AddMonoidHom.mem_range]
  simp only [IsDouble,nsmulAddMonoidHom_apply,two_nsmul]

variable (repr : ∀ P : (E a b r s).toAffine.Point, ∃ B, Represents P B)
    [CharZero F]

def pointOrbit (P : (E a b r s).toAffine.Point) : SolubleClasses a b r s :=
  ⟨Quotient.mk _ (repr P).choose,_,rfl,(repr P).choose_spec.label_eq,(repr P).choose_spec.soluble⟩

variable (hd : (E a b r s).Δ ≠ 0) (hm : r+2*s ≠ 0)

include hd hm in
lemma pointOrbit_surj : Function.Surjective (pointOrbit repr) := by
  rintro ⟨q,B,hB,hl,hs⟩
  obtain ⟨P,hP⟩ := exists_class hd hm hl hs
  refine ⟨P,Subtype.ext (Eq.trans ?_ hB)⟩
  exact Quotient.sound (MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr (hP _ (repr P).choose_spec)))

variable (hinj : ∀ {P Q : (E a b r s).toAffine.Point} {B C : Mat F},
  Represents P B → Represents Q C → ((∃ g : Orbit.G F, g • B = C) ↔ IsDouble (P-Q)))

include hinj in
lemma pointOrbit_eq (P Q : (E a b r s).toAffine.Point) :
    pointOrbit repr P = pointOrbit repr Q ↔
      (QuotientAddGroup.mk P : PointClasses a b r s) = QuotientAddGroup.mk Q := by
  rw [eq_comm,pointClasses_eq,← hinj (repr P).choose_spec (repr Q).choose_spec,
    Subtype.ext_iff,pointOrbit,pointOrbit,Quotient.eq,MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]

def quotientToSoluble : PointClasses a b r s ≃ SolubleClasses a b r s :=
  Equiv.ofBijective (Quotient.lift (pointOrbit repr)
    (fun _ _ e => (pointOrbit_eq repr hinj _ _).mpr (Quotient.sound e))) (by
      constructor
      · intro c d
        induction c using Quotient.inductionOn with
        | _ P =>
        induction d using Quotient.inductionOn with
        | _ Q =>
        exact (pointOrbit_eq repr hinj P Q).mp
      · intro c
        obtain ⟨P,hP⟩ := pointOrbit_surj repr hd hm c
        exact ⟨QuotientAddGroup.mk P,hP⟩)

end TwoMarked.LocalLift
#print axioms TwoMarked.LocalLift.quotientToSoluble
