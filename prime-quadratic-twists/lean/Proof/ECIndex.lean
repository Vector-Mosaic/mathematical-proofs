import ECPair

/-!
# Isomorphism classes of supersingular pairs

The integer multiplier records preservation of the cyclic subgroup. At
a positive level, a degree-one isogeny preserving that subgroup in one
direction maps it onto the subgroup, since their orders agree. The dual
therefore supplies the reverse relation.
-/

noncomputable section
namespace PrimeTwists.Elliptic

open TauCeti Isogeny
open scoped Classical WeierstrassCurve

namespace Pair

variable {F : Type} [Field F] {n : ℕ}

/-- A degree-one isogeny preserving the specified cyclic subgroups.
The chosen generators need not be carried to each other. -/
def Equivalent (A B : Pair F n) : Prop :=
  ∃ e : Isogeny A.W.toAffine B.W.toAffine, e.degree = 1 ∧
    ∃ k : ℤ, (Hom.ofIsogeny e).pointMap A.T = k • B.T

namespace Equivalent

theorem refl (A : Pair F n) : A.Equivalent A := by
  refine ⟨Isogeny.id A.W.toAffine, degree_id _, 1, ?_⟩
  rw [← Hom.id_def, Hom.id_pointMap, one_smul]

variable {A B C : Pair F n}

theorem trans (hab : A.Equivalent B) (hbc : B.Equivalent C) : A.Equivalent C := by
  obtain ⟨f, hf, a, ha⟩ := hab
  obtain ⟨g, hg, b, hb⟩ := hbc
  refine ⟨g.comp f, by rw [degree_comp, hg, hf, one_mul], a * b, ?_⟩
  rw [← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, ha, Hom.pointMap_zsmul, hb,
    mul_smul]

/-- The image of the generator still generates the entire target subgroup. -/
theorem generated [NeZero n] (e : Isogeny A.W.toAffine B.W.toAffine)
    (he : e.degree = 1) (hk : ∃ k : ℤ, (Hom.ofIsogeny e).pointMap A.T = k • B.T) :
    AddSubgroup.zmultiples ((Hom.ofIsogeny e).pointMap A.T) = AddSubgroup.zmultiples B.T := by
  have hcard : Nat.card (AddSubgroup.zmultiples B.T) = n :=
    (Nat.card_zmultiples _).trans B.ht
  have : Finite (AddSubgroup.zmultiples B.T) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact NeZero.ne n)
  have hleft : Function.LeftInverse (Hom.ofIsogeny e.dual).pointMap
      (Hom.ofIsogeny e).pointMap := by
    intro P
    rw [pointMap_dual_pointMap, he, one_smul]
  apply AddSubgroup.eq_of_le_of_card_ge
  · obtain ⟨k, hk⟩ := hk
    exact AddSubgroup.zmultiples_le.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, hk.symm⟩)
  · rw [hcard, Nat.card_zmultiples]
    exact ((addOrderOf_injective (Hom.ofIsogeny e).pointMapHom hleft.injective A.T).trans A.ht).ge

theorem symm [NeZero n] (hab : A.Equivalent B) : B.Equivalent A := by
  obtain ⟨e, he, hk⟩ := hab
  have h : B.T ∈ AddSubgroup.zmultiples ((Hom.ofIsogeny e).pointMap A.T) := by
    rw [generated (A := A) (B := B) e he hk]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨k, hkt⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  refine ⟨e.dual, e.degree_dual.trans he, k, ?_⟩
  rw [← hkt, Hom.pointMap_zsmul, pointMap_dual_pointMap, he, one_smul]

end Equivalent

theorem equivalence [NeZero n] : Equivalence (Equivalent (F := F) (n := n)) :=
  ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

end Pair

def pairSetoid (F : Type) [Field F] (n : ℕ) [NeZero n] : Setoid (Pair F n) where
  r := Pair.Equivalent
  iseqv := Pair.equivalence

abbrev Index (F : Type) [Field F] (n : ℕ) [NeZero n] := Quotient (pairSetoid F n)

def representative {F : Type} [Field F] {n : ℕ} [NeZero n] (i : Index F n) : Pair F n := i.out

theorem rep_eq {F : Type} [Field F] {n : ℕ} [NeZero n] {i j : Index F n}
    (h : Pair.Equivalent (representative i) (representative j)) : i = j :=
  (Quotient.out_eq i).symm.trans ((Quotient.sound h).trans (Quotient.out_eq j))

#print axioms Pair.equivalence
#print axioms rep_eq

end PrimeTwists.Elliptic
