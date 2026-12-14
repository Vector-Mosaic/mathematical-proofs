import QRDouble
import KDFrobCM
import HEtale

/-!
# Specializing after two cyclic quotients

At the second prime q the first quotient has odd degree prime to q,
so reduction on its kernel is injective. On the resulting good model
all q-torsion is formal. Indeed the dual isogeny sends each q-torsion
point back to a formal point. Its image under the original map is
the multiple by the degree, which is invertible on q-torsion.
-/

noncomputable section
namespace PrimeTwists.Descent

open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {B : ShortCurve} {n p q : ℕ} {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K}

/-- Transfer vanishing of q-torsion under reduction through an odd-degree
isogeny prime to q. The source and target equations may both be nonintegral. -/
theorem formal_torsion_after_quotient [Fact q.Prime] (t : Fibre B q)
    {W V : WeierstrassCurve Tate.K} [W.IsElliptic] [V.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine) (ho : Odd φ.degree)
    (hc : q.Coprime φ.degree)
    (hi : ∃ M : Good t, ∃ e : Isogeny W.toAffine M.W.toAffine,
      e.degree = 1 ∧ ∀ X, q • X = 0 → M.red (e.toPointHom X) = 0) :
    ∃ N : Good t, ∃ f : Isogeny V.toAffine N.W.toAffine,
      f.degree = 1 ∧ ∀ Y, q • Y = 0 → N.red (f.toPointHom Y) = 0 := by
  obtain ⟨M,e,he,hM⟩ := hi
  have hformal (X : M.up) (hX : q • X = 0) : M.red X = 0 := by
    have h := hM (e.dual.toPointHom X) (by rw [← map_nsmul, hX, map_zero])
    rwa [← Hom.pointMap_ofIsogeny_eq_toPointHom e.dual,
      ← Hom.pointMap_ofIsogeny_eq_toPointHom e, pointMap_pointMap_dual, he, one_smul] at h
  let ψ := φ.comp e.dual
  have hd : ψ.degree = φ.degree := by
    rw [show ψ = φ.comp e.dual from rfl, degree_comp, degree_dual, he, mul_one]
  have hk (X : M.up) (hX : ψ.toPointHom X = 0) (hr : M.red X = 0) : X = 0 := by
    apply reduce_zero t (W := M.W) _ hr
    refine ⟨ψ.degree, by rw [hd]; exact hc, ?_⟩
    rw [← pointMap_dual_pointMap ψ, Hom.pointMap_ofIsogeny_eq_toPointHom ψ, hX,
      Hom.pointMap_zero]
  obtain ⟨N,f,hf,hred⟩ := Hecke.etale_quotient_of_odd M ψ (hd.symm ▸ ho) hk
  refine ⟨N,f,hf,fun Y hY ↦ ?_⟩
  have hq : q • N.red (f.toPointHom Y) = 0 := by
    rw [← map_nsmul, ← map_nsmul, hY, map_zero, map_zero]
  have hp := hred (ψ.dual.toPointHom Y)
    (hformal _ (by rw [← map_nsmul, hY, map_zero]))
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom ψ.dual,
    ← Hom.pointMap_ofIsogeny_eq_toPointHom ψ, pointMap_pointMap_dual,
    hd, map_nsmul, map_nsmul] at hp
  by_contra hne
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_eq_prime hq hne] at hp
  exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp hc hp

/-- At an inert second prime, conjugation followed by specialization of
a double neighbor gives Frobenius on the corresponding single neighbor. -/
theorem red_act_doubleNeighbor (P : Parameter B n) [Fact p.Prime] [Fact q.Prime]
    (t : Fibre B q) (h3 : 3 < q) (hp : p ≠ 2) (hpq : p ≠ q)
    (hc : p.Coprime n) (hd : q.Coprime n)
    (D : Family Tate.K F (cmType τ)) (hs : SplitField n F)
    (hi : legendreSym q (NumberField.discr F.K) = -1)
    (i : F.Pic) (T : (D.W i).toAffine.Point) (ht : addOrderOf T = n)
    (U : Lines (D.W i) p) (V : Lines (D.W i) q) (g : GQ)
    (v : Values n t) (hv : ∀ (M : Good t) (X : M.up), addOrderOf X = n →
      v.atPair M.bar (M.red X) = t.red (P.overQbar M.W X)) :
    t.red (Tate.act B.model g (doubleNeighbor P (D.W i) T U V hpq)) =
      t.F (t.red (Tate.act B.model g (neighbor P (D.W i) T U))) := by
  rw [doubleNeighbor, neighbor_lineProjection P (D.W i) T U]
  refine red_act_neighbor_all P _ _ _ (lineProjection_order _ _ _ ht hc) hd g v hv ?_
  let φ := (lineProjection (D.W i) U).map g.toRingHom
  have he : φ.degree = p := ((lineProjection (D.W i) U).degree_map _).trans
    (lineProjection_degree _ _)
  exact formal_torsion_after_quotient t φ
    (he.symm ▸ (Fact.out : p.Prime).odd_of_ne_two hp)
    (by rw [he]; exact (Nat.coprime_primes Fact.out Fact.out).mpr hpq.symm)
    (cm_inert_model t h3 D hs hi i g)

#print axioms formal_torsion_after_quotient
#print axioms red_act_doubleNeighbor

end PrimeTwists.Descent
