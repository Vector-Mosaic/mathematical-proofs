import KDDet
import KDWheelGal
import ECCompose

/-!
# Transport of prime-order subgroups through isogenies and conjugation

An isogeny of degree prime to p preserves the order of every p-torsion point.
This makes the induced linear map injective, and equality of the two p-torsion
cardinalities makes it bijective. Conjugating the equation first gives the
corresponding transport of subgroups on conjugate curves.
-/

noncomputable section

open scoped Classical WeierstrassCurve
open TauCeti Isogeny WeierstrassCurve.Affine

namespace PrimeTwists.Descent

variable {W V : WeierstrassCurve Tate.K} [W.IsElliptic] [V.IsElliptic]
    {p : ℕ} [Fact p.Prime]

private theorem torsion_bijective (e : Isogeny W.toAffine V.toAffine) (hp : e.degree.Coprime p) :
    Function.Bijective ((Hom.ofIsogeny e).torsionLinearMap p) := by
  have hi : ((p : ℤ) : Tate.K) ≠ 0 := by
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hV : Nat.card (AddSubgroup.torsionBy V.toAffine.Point (p : ℤ)) = p^2 :=
    V.natCard_torsionBy hi
  have : Finite (AddSubgroup.torsionBy V.toAffine.Point (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (hV.trans_ne (pow_ne_zero 2 (NeZero.ne p)))
  apply (Nat.bijective_iff_injective_and_card _).mpr
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, (W.natCard_torsionBy hi).trans hV.symm⟩
  intro X hX
  have hd : addOrderOf X.val ∣ p :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (AddSubgroup.torsionBy.nsmul_iff.mp X.property)
  have h := Elliptic.preserved_order e (hp.of_dvd_right hd) X.val rfl
  have hz : (Hom.ofIsogeny e).pointMap X.val = 0 := by
    rw [← Hom.torsionLinearMap_apply _ p X, hX]
    rfl
  rw [hz, addOrderOf_zero] at h
  have hx := addOrderOf_nsmul_eq_zero X.val
  rw [← h, one_smul] at hx
  exact Subtype.ext hx

/-- The linear equivalence on p-torsion induced by an isogeny of degree prime to p. -/
def isogenyLinear (e : Isogeny W.toAffine V.toAffine) (hp : e.degree.Coprime p) :
    AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ≃ₗ[ZMod p]
      AddSubgroup.torsionBy V.toAffine.Point (p : ℤ) :=
  LinearEquiv.ofBijective _ (torsion_bijective e hp)

@[simp] theorem isogenyLinear_apply (e : Isogeny W.toAffine V.toAffine)
    (hp : e.degree.Coprime p) (X : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) :
    (isogenyLinear e hp X).val = e.toPointHom X.val :=
  (Hom.torsionLinearMap_apply _ p X).trans (Hom.pointMap_ofIsogeny_eq_toPointHom e X.val)

theorem exists_isogenyLinear (e : Isogeny W.toAffine V.toAffine) (hp : e.degree.Coprime p) :
    ∃ f : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ≃ₗ[ZMod p]
        AddSubgroup.torsionBy V.toAffine.Point (p : ℤ),
      ∀ X, (f X).val = e.toPointHom X.val :=
  ⟨isogenyLinear e hp, isogenyLinear_apply e hp⟩

variable (W)

private def conjugateTorsion (g : GQ) (p : ℕ) [Fact p.Prime] :
    AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ≃ₗ[ZMod p]
      AddSubgroup.torsionBy (W.map g.toRingHom).toAffine.Point (p : ℤ) :=
  let f : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ≃+
      AddSubgroup.torsionBy (W.map g.toRingHom).toAffine.Point (p : ℤ) :=
    AddEquiv.ofBijective (W.torsionMapAlong g.toRingHom (p : ℤ))
      (W.torsionMapAlong_bijective g.toRingHom (by
        rw [Int.cast_natCast]
        exact Nat.cast_ne_zero.mpr (NeZero.ne p)))
  f.toLinearEquiv (fun a x ↦ by
    rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul])

/-- Conjugate p-torsion by g and then apply the given isogeny. -/
def conjugateLinear (g : GQ) (e : Isogeny (W.map g.toRingHom).toAffine V.toAffine)
    (hp : e.degree.Coprime p) :
    AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ≃ₗ[ZMod p]
      AddSubgroup.torsionBy V.toAffine.Point (p : ℤ) :=
  (conjugateTorsion W g p).trans (isogenyLinear e hp)

@[simp] theorem conjugateLinear_apply (g : GQ)
    (e : Isogeny (W.map g.toRingHom).toAffine V.toAffine)
    (hp : e.degree.Coprime p) (X : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) :
    (conjugateLinear W g e hp X).val =
      e.toPointHom (X.val.mapAlong g.toRingHom g.toRingHom.injective) :=
  isogenyLinear_apply e hp (conjugateTorsion W g p X)

theorem exists_conjugateLinear (g : GQ)
    (e : Isogeny (W.map g.toRingHom).toAffine V.toAffine) (hp : e.degree.Coprime p) :
    ∃ f : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ) ≃ₗ[ZMod p]
        AddSubgroup.torsionBy V.toAffine.Point (p : ℤ),
      ∀ X, (f X).val = e.toPointHom (X.val.mapAlong g.toRingHom g.toRingHom.injective) :=
  ⟨conjugateLinear W g e hp, conjugateLinear_apply W g e hp⟩

#print axioms exists_isogenyLinear
#print axioms exists_conjugateLinear

end PrimeTwists.Descent
