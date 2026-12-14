import KDQuot
import ECParamAlgebraic
import ECValues

/-!
# Frobenius on values of marked pairs

An isogeny of degree p whose geometric kernel reduces to the origin induces
Frobenius on the specialized parameter. Negation on the target is an
isomorphism, so the pointwise sign in the quotient formula disappears.
The origin is preserved by the isogenies and by Frobenius, including
when the marking has order one.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open Elliptic Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime] {s : Fibre B p}

private theorem value_cast (v : Values n s)
    {W V : WeierstrassCurve s.field} [W.IsElliptic] [V.IsElliptic]
    (he : W = V) (T : W.toAffine.Point) (U : V.toAffine.Point)
    (h : let Q := (AddEquiv.cast (M := fun A : WeierstrassCurve s.field ↦ A.toAffine.Point) he) T
         Q = U ∨ Q = -U) :
    v.atPair W T = v.atPair V U := by
  subst V
  change T = U ∨ T = -U at h
  rcases h with rfl | rfl
  · rfl
  · have hneg := v.iso W W (negIsogeny W.toAffine) (degree_negIsogeny _) U
    rwa [Hom.ofIsogeny_negIsogeny, Hom.neg_pointMap, Hom.one_def, Hom.id_pointMap] at hneg

variable (P : Parameter B n) (v : Values n s)
    (hv : ∀ (M : Good s) (U : M.up), addOrderOf U = n →
      v.atPair M.bar (M.red U) = s.red (P.overQbar M.W U))
    (hc : p.Coprime n) (M : Good s)
    {W V : WeierstrassCurve Tate.K} [W.IsElliptic] [V.IsElliptic]

include hv hc

/-- A connected kernel on the good model yields Frobenius on the parameter. -/
theorem frobenius_value (T : M.up) (ht : addOrderOf T = n)
    (φ : Isogeny M.W.toAffine V.toAffine) (hd : φ.degree = p)
    (hk : ∀ U, φ.toPointHom U = 0 → M.red U = 0) :
    s.red (P.overQbar V (φ.toPointHom T)) = s.F (s.red (P.overQbar M.W T)) := by
  have ha : Away p T := ⟨n, hc, by rw [← ht, addOrderOf_nsmul_eq_zero]⟩
  obtain ⟨N, e, hb, he, hr⟩ := frobenius_quotient M φ hd hk
  have hu : addOrderOf (φ.toPointHom T) = n := by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact preserved_order φ (by rwa [hd]) T ht
  have hz := preserved_order e (by rw [he]; exact Nat.coprime_one_left n) _ hu
  have hi := P.overQbar_iso V N.W e he _ hu
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom] at hi hz
  rw [← hi, ← hv N _ hz, ← hv M T ht, v.power]
  apply value_cast v hb
  by_cases h : M.red T = 0
  · have hz := reduce_zero s (W := M.W) ha h
    subst T
    left
    simp only [map_zero, Hom.pointMap_zero]
  · exact hr T h

/-- The same assertion when the source is presented by an arbitrary
equation with a chosen isomorphism to the good model. -/
theorem frobenius_value_iso (e : Isogeny W.toAffine M.W.toAffine) (he : e.degree = 1)
    (T : W.toAffine.Point) (ht : addOrderOf T = n)
    (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = p)
    (hk : ∀ U, φ.toPointHom U = 0 → M.red (e.toPointHom U) = 0) :
    s.red (P.overQbar V (φ.toPointHom T)) = s.F (s.red (P.overQbar W T)) := by
  let ψ := φ.comp e.dual
  have hψ : ψ.degree = p := by
    unfold ψ
    rw [degree_comp, degree_dual, he, mul_one, hd]
  have hker : ∀ U, ψ.toPointHom U = 0 → M.red U = 0 := by
    intro U hu
    change (φ.comp e.dual).toPointHom U = 0 at hu
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_comp_ofIsogeny,
      Hom.comp_pointMap, Hom.pointMap_ofIsogeny_eq_toPointHom φ] at hu
    have hh := hk _ hu
    rwa [← Hom.pointMap_ofIsogeny_eq_toPointHom e, pointMap_pointMap_dual, he, one_smul] at hh
  have ht' := preserved_order e (by rw [he]; exact Nat.coprime_one_left n) _ ht
  have h := frobenius_value P v hv hc M _ ht' ψ hψ hker
  unfold ψ at h
  rwa [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_comp_ofIsogeny,
    Hom.comp_pointMap, pointMap_dual_pointMap, he, one_smul,
    Hom.pointMap_ofIsogeny_eq_toPointHom φ, P.overQbar_iso _ _ e he T ht] at h

#print axioms frobenius_value
#print axioms frobenius_value_iso

end PrimeTwists.Descent
