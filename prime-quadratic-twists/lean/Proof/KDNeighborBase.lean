import KDWheelSubgroup
import ECGoodModel
import ECParamAlgebraic

/-!
# The parameter on a cyclic Vélu quotient

Each subgroup of order p in the p-torsion gives a quotient with that
kernel. Its parameter value can equally be computed on any quotient of
degree p killing the same subgroup. Conjugating the Vélu map then gives
a quotient on the conjugate curve with the conjugate parameter value.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open Elliptic Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n : ℕ} (P : Parameter B n)
    (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point)
    {p : ℕ} [Fact p.Prime]
    (U : KDSubgroup p (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)))

namespace Neighbor

private def subgroup : AddSubgroup (W⁄Tate.K).toAffine.Point :=
  U.val.map ((Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom.comp
    (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)).subtype)

omit [W.IsElliptic] [Fact p.Prime] in
private theorem subgroup_card : Nat.card (subgroup W U) = p := by
  unfold subgroup
  refine (AddSubgroup.card_map_of_injective ?_).trans U.property
  intro x y h
  exact Subtype.ext ((Point.equivBaseChangeSelf W.toAffine).injective h)

private instance : Finite (subgroup W U) :=
  Nat.finite_of_card_ne_zero ((subgroup_card W U).trans_ne (Fact.out : p.Prime).ne_zero)

private abbrev target := veluCurve W.toAffine (subgroup W U)

private abbrev quotient : Isogeny W.toAffine (target W U).toAffine :=
  veluIsogeny W.toAffine (subgroup W U)

private theorem degree : (quotient W U).degree = p :=
  (degree_veluIsogeny _ _).trans (subgroup_card W U)

private theorem kills (Q : AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) (hQ : Q ∈ U.val) :
    (quotient W U).toPointHom Q.val = 0 := by
  rw [← mem_ker_iff_toPointHom_eq_zero, quotient, ker_veluIsogeny]
  exact ⟨Q, hQ, rfl⟩

end Neighbor

open Neighbor

/-- Value of the marked curve obtained by quotienting by U. -/
def neighbor : Tate.Points B.model :=
  P.overQbar (target W U) ((quotient W U).toPointHom T)

variable (ht : addOrderOf T = n) (hc : p.Coprime n)
include ht hc

/-- The quotient parameter is invariant under the choice of target equation. -/
theorem neighbor_eq {V : WeierstrassCurve Tate.K} [V.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = p)
    (hk : ∀ Q ∈ U.val, φ.toPointHom Q.val = 0) :
    neighbor P W T U = P.overQbar V (φ.toPointHom T) := by
  have hle : subgroup W U ≤ φ.ker := by
    rintro _ ⟨Q,hQ,rfl⟩
    exact (φ.mem_ker_iff_toPointHom_eq_zero _).mpr (hk Q hQ)
  obtain ⟨e,he,-⟩ := (existsUnique_comp_veluIsogeny_eq_iff_le_ker W.toAffine
    (subgroup W U) φ).mpr hle
  have hd' : e.degree = 1 := by
    have h := congrArg Isogeny.degree he
    rw [degree_comp, degree_veluIsogeny, subgroup_card, hd] at h
    exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos (h.trans (one_mul p).symm)
  have hu := preserved_order (quotient W U) (by rw [degree]; exact hc) _ ht
  have h := P.overQbar_iso (target W U) V e hd' _ hu
  rw [← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, quotient, he,
    Hom.pointMap_ofIsogeny_eq_toPointHom, Hom.pointMap_ofIsogeny_eq_toPointHom] at h
  exact h.symm

/-- Base change of the chosen quotient computes its conjugate value. -/
theorem act_neighbor_exists (g : GQ) :
    ∃ (V : WeierstrassCurve Tate.K) (_ : V.IsElliptic)
      (φ : Isogeny (W.map g.toRingHom).toAffine V.toAffine),
      φ.degree = p ∧
      (∀ Q ∈ U.val, φ.toPointHom (Q.val.mapAlong g.toRingHom g.toRingHom.injective) = 0) ∧
      Tate.act B.model g (neighbor P W T U) =
        P.overQbar V (φ.toPointHom (T.mapAlong g.toRingHom g.toRingHom.injective)) := by
  refine ⟨(target W U).map g.toRingHom, inferInstance, (quotient W U).map g.toRingHom,
    ((quotient W U).degree_map _).trans (degree W U), ?_, ?_⟩
  · intro Q hQ
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_map, Hom.pointMap_map,
      Hom.pointMap_ofIsogeny_eq_toPointHom, kills W U Q hQ, Point.mapAlong_zero]
  · have hu := preserved_order (quotient W U) (by rw [degree]; exact hc) _ ht
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom] at hu
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_map, Hom.pointMap_map,
      Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact (P.overQbar_galois _ _ hu g).symm

#print axioms neighbor_eq
#print axioms act_neighbor_exists

end PrimeTwists.Descent
