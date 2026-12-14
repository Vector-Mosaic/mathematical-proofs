import KDNeighborBase
import KDWheelGal
import KDIsogGal
import KDQuotValue

/-!
# Galois action and specialization of cyclic neighbors

A stabilizer of the marked equation permutes the neighbors through
its action on the lines in the p-torsion. If all p-torsion on a good
model of the conjugate curve specializes to zero, every neighbor
specializes to the Frobenius image of the conjugate value.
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
    (ht : addOrderOf T = n) (hc : p.Coprime n)
include ht hc

private theorem neighbor_cast_eq {A V : WeierstrassCurve Tate.K} [A.IsElliptic] [V.IsElliptic]
    (ha : A = W) (R : A.toAffine.Point)
    (hr : (AddEquiv.cast (M := fun X : WeierstrassCurve Tate.K ↦ X.toAffine.Point) ha) R = T)
    (φ : Isogeny A.toAffine V.toAffine) (hd : φ.degree = p)
    (hk : ∀ Q ∈ U.val, ∃ Z : A.toAffine.Point, φ.toPointHom Z = 0 ∧
      (AddEquiv.cast (M := fun X : WeierstrassCurve Tate.K ↦ X.toAffine.Point) ha) Z = Q.val) :
    neighbor P W T U = P.overQbar V (φ.toPointHom R) := by
  subst A
  change R = T at hr
  subst R
  apply neighbor_eq P W T U ht hc φ hd
  intro Q hQ
  obtain ⟨Z,hz,h⟩ := hk Q hQ
  change Z = Q.val at h
  exact h ▸ hz

/-- The stabilizer of the marked equation acts on its neighbors through
the induced action on the cyclic kernels. -/
theorem act_neighbor {g : GQ} (hg : W.map g.toRingHom = W) (hT : galPoint hg T = T) :
    Tate.act B.model g (neighbor P W T U) =
      neighbor P W T (Wheel.move (galTorsion hg p) U) := by
  obtain ⟨V, hV, φ, hd, hk, hv⟩ := act_neighbor_exists P W T U ht hc g
  refine hv.trans (neighbor_cast_eq P W T _ ht hc hg
    (T.mapAlong g.toRingHom g.toRingHom.injective) hT φ hd ?_).symm
  rintro _ ⟨Q,hQ,rfl⟩
  exact ⟨_, hk Q hQ, rfl⟩

/-- Reduction after arbitrary conjugation, with the hypothesis on the
whole p-torsion independent of the chosen subgroup. This includes n = 1. -/
theorem red_act_neighbor_all (g : GQ) {s : Fibre B p}
    (v : Values n s) (hv : ∀ (M : Good s) (X : M.up), addOrderOf X = n →
      v.atPair M.bar (M.red X) = s.red (P.overQbar M.W X))
    (hi : ∃ M : Good s, ∃ e : Isogeny (W.map g.toRingHom).toAffine M.W.toAffine,
      e.degree = 1 ∧ ∀ Q, p • Q = 0 → M.red (e.toPointHom Q) = 0) :
    s.red (Tate.act B.model g (neighbor P W T U)) =
      s.F (s.red (Tate.act B.model g (P.overQbar W T))) := by
  obtain ⟨M,e,he,hM⟩ := hi
  obtain ⟨V,hV,φ,hd,_,h⟩ := act_neighbor_exists P W T U ht hc g
  let f := g.toRingHom
  let d : W.toAffine.Point →+ (W.map f).toAffine.Point :=
    AddMonoidHom.mk' (Point.mapAlong f f.injective) (Point.mapAlong_add f f.injective)
  have hr : addOrderOf (T.mapAlong f f.injective) = n :=
    (addOrderOf_injective d (Point.mapAlong_injective f f.injective) T).trans ht
  rw [h, ← P.overQbar_galois W T ht g]
  apply frobenius_value_iso P v hv hc M e he _ hr φ hd
  intro Q hQ
  apply hM
  rw [← hd, ← pointMap_dual_pointMap φ, Hom.pointMap_ofIsogeny_eq_toPointHom φ, hQ,
    Hom.pointMap_zero]

/-- The specialization formula at levels greater than one. -/
theorem red_act_neighbor (g : GQ) (hn : 1 < n) {s : Fibre B p}
    (v : Values n s) (hv : ∀ (M : Good s) (X : M.up), addOrderOf X = n →
      v.atPair M.bar (M.red X) = s.red (P.overQbar M.W X))
    (hi : ∃ M : Good s, ∃ e : Isogeny (W.map g.toRingHom).toAffine M.W.toAffine,
      e.degree = 1 ∧ ∀ Q, p • Q = 0 → M.red (e.toPointHom Q) = 0) :
    s.red (Tate.act B.model g (neighbor P W T U)) =
      s.F (s.red (Tate.act B.model g (P.overQbar W T))) := by
  have _ := hn
  exact red_act_neighbor_all P W T U ht hc g v hv hi

#print axioms act_neighbor
#print axioms red_act_neighbor_all
#print axioms red_act_neighbor

end PrimeTwists.Descent
