import ECIdealData

/-!
# Composition of equivariant isogenies

Intertwining CM actions is stable under composition and taking the inverse
of an isomorphism. An isogeny also preserves the exact order of points
whose order is coprime to its degree.
-/

namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] {F : Domain} {n : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

theorem Intertwines.trans {U : WeierstrassCurve K} [U.IsElliptic]
    {a : 𝓞 F.K →+* Endo W} {b : 𝓞 F.K →+* Endo V} {c : 𝓞 F.K →+* Endo U}
    {e : Isogeny W.toAffine V.toAffine} {d : Isogeny V.toAffine U.toAffine}
    (he : Intertwines (F := F) a b e) (hd : Intertwines (F := F) b c d) :
    Intertwines (F := F) a c (d.comp e) := by
  intro z
  rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc, hd z, Hom.comp_assoc,
    he z, Hom.comp_assoc]

theorem Intertwines.inverse {a : 𝓞 F.K →+* Endo W} {b : 𝓞 F.K →+* Endo V}
    {e : Isogeny W.toAffine V.toAffine}
    (h : Intertwines (F := F) a b e) (he : e.degree = 1) :
    Intertwines (F := F) b a e.dual := by
  intro z
  let f := Hom.ofIsogeny e
  have hd : f.degree = 1 := (Hom.degree_ofIsogeny e).trans he
  have hi : f.dual.comp f = Hom.id W.toAffine := by
    rw [Hom.dual_comp_self, hd, one_smul]
  have hj : f.comp f.dual = Hom.id V.toAffine := by
    rw [Hom.comp_dual_self, hd, one_smul]
  rw [← Hom.dual_ofIsogeny]
  calc
    _ = f.dual.comp ((f.comp (a z)).comp f.dual) := by
      rw [← Hom.comp_assoc, ← Hom.comp_assoc, hi, Hom.id_comp]
    _ = _ := by rw [← h z, Hom.comp_assoc, hj, Hom.comp_id]

/-- Apply the dual to a vanishing multiple of the image, then cancel the degree. -/
theorem preserved_order (e : Isogeny W.toAffine V.toAffine) (hc : e.degree.Coprime n)
    (T : W.toAffine.Point) (ht : addOrderOf T = n) :
    addOrderOf ((Hom.ofIsogeny e).pointMap T) = n := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← Hom.pointMap_nsmul, ← ht,
      addOrderOf_nsmul_eq_zero, Hom.pointMap_zero]
  · apply hc.symm.dvd_of_dvd_mul_right
    rw [← ht, addOrderOf_dvd_iff_nsmul_eq_zero, mul_smul, ← pointMap_dual_pointMap e T,
      ← Hom.pointMap_nsmul, addOrderOf_nsmul_eq_zero, Hom.pointMap_zero]

#print axioms Intertwines.trans
#print axioms Intertwines.inverse
#print axioms preserved_order

end PrimeTwists.Elliptic
