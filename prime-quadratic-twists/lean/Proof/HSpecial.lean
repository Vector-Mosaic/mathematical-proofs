import HDirections
import HDual
import KDPoly
import ECGoodExists

/-!
# Specialization of the cyclic Hecke sum

Choose one nonzero p-torsion point reducing to zero. Its line contributes
F(y), and this same formal point is outside every other kernel. Hence each
other value z satisfies F(z) = y by the dual isogeny. Applying F to the
entire sum gives F²(y) + p y, including in the supersingular case.
-/

noncomputable section
namespace PrimeTwists.Hecke

open Descent Canonical Elliptic Elliptic.Specialize TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p n : ℕ} [Fact p.Prime] {s : Fibre B p}

/-- One forward value and p inverse values give the trace. -/
theorem trace_of_one (y : s.points) (a : Fin (p+1) → s.points)
    (i : Fin (p+1)) (hi : a i = s.F y) (h : ∀ j, j ≠ i → s.F (a j) = y) :
    (∑ j, a j) = fibreTrace s • y := by
  apply s.F.injective
  rw [map_sum, map_zsmul, ← fibre_poly, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi]
  congr 1
  calc
    _ = ∑ _j ∈ (Finset.univ.erase i), y :=
      Finset.sum_congr rfl fun j hj => h j (Finset.mem_erase.mp hj).1
    _ = p • y := by simp

variable {W V : WeierstrassCurve Tate.K} [W.IsElliptic] [V.IsElliptic]

private theorem after_change {M : Good s} (e : Isogeny W.toAffine M.W.toAffine)
    (he : e.degree = 1) (φ : Isogeny W.toAffine V.toAffine) (X : W.toAffine.Point) :
    (φ.comp e.dual).toPointHom (e.toPointHom X) = φ.toPointHom X := by
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_comp_ofIsogeny,
    Hom.comp_pointMap, ← Hom.pointMap_ofIsogeny_eq_toPointHom e,
    pointMap_dual_pointMap, he, one_smul, Hom.pointMap_ofIsogeny_eq_toPointHom φ]


/-- Move the source to a good equation without changing either the
kernel incidence or the marked values. -/
private theorem trace_after_change (P : Parameter B n) (v : Values n s)
    (hv : ∀ (M : Good s) (U : M.up), addOrderOf U = n →
      v.atPair M.bar (M.red U) = s.red (P.overQbar M.W U))
    (hc : p.Coprime n) (M : Good s) (e : Isogeny W.toAffine M.W.toAffine)
    (he : e.degree = 1) (T : W.toAffine.Point) (ht : addOrderOf T = n)
    (V : Fin (p+1) → WeierstrassCurve Tate.K) [∀ i, (V i).IsElliptic]
    (φ : ∀ i, Isogeny W.toAffine (V i).toAffine) (hd : ∀ i, (φ i).degree = p)
    (X : W.toAffine.Point) (hne : X ≠ 0) (htor : p • X = 0)
    (hr : M.red (e.toPointHom X) = 0) (hu : ∃! i, (φ i).toPointHom X = 0) :
    (∑ i, s.red (P.overQbar (V i) ((φ i).toPointHom T))) =
      fibreTrace s • s.red (P.overQbar W T) := by
  let ψ := fun i => (φ i).comp e.dual
  have hd' (i) : (ψ i).degree = p := by
    rw [show ψ i = (φ i).comp e.dual from rfl, degree_comp, degree_dual, he, mul_one, hd]
  have hp : p • e.toPointHom X = 0 := by rw [← map_nsmul, htor, map_zero]
  have hx : e.toPointHom X ≠ 0 := by
    intro h
    have ho := preserved_order e (by rw [he]; exact Nat.coprime_one_left p) X
      (addOrderOf_eq_prime htor hne)
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom, h, addOrderOf_zero] at ho
    exact (Fact.out : p.Prime).ne_one ho.symm
  have ht' := preserved_order e (by rw [he]; exact Nat.coprime_one_left n) T ht
  have heq := P.overQbar_iso W M.W e he T ht
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom] at ht' heq
  obtain ⟨i,hi,honly⟩ := hu
  apply trace_of_one (s := s) _ _ i
  · have hk : (ψ i).toPointHom (e.toPointHom X) = 0 :=
      (after_change e he (φ i) X).trans hi
    have hall := (prime_kernel_cases M (ψ i) (hd' i)).resolve_right (fun h => hx (h _ hk hr))
    have h := frobenius_value P v hv hc M _ ht' (ψ i) (hd' i) hall
    rw [heq, show ψ i = (φ i).comp e.dual from rfl, after_change e he] at h
    exact h
  · intro j hji
    have hk : (ψ j).toPointHom (e.toPointHom X) ≠ 0 := by
      intro hz
      exact hji (honly j ((after_change e he (φ j) X).symm.trans hz))
    have h := dual_frobenius_value P v hv hc M _ ht' (ψ j) (hd' j)
      ⟨_, hx, hp, hr, hk⟩
    rw [heq, show ψ j = (φ j).comp e.dual from rfl, after_change e he] at h
    exact h


/-- At a chosen place with integral j, the full sum over degree-p
quotients specializes to the Frobenius trace times the original value. -/
theorem total_red (s : Fibre B p) (hp : 3 < p) (hc : p.Coprime n)
    (P : Parameter B n) (v : Values n s)
    (hv : ∀ (M : Good s) (U : M.up), addOrderOf U = n →
      v.atPair M.bar (M.red U) = s.red (P.overQbar M.W U))
    (W : WeierstrassCurve Tate.K) [W.IsElliptic] (hgood : s.v W.j ≤ 1)
    (T : W.toAffine.Point) (ht : addOrderOf T = n) (u : Fin (p+1) → W.toAffine.Point)
    (hu : Directions p u) :
    s.red (total P p (fibreTrace s) W T u hu) = 0 := by
  obtain ⟨M,e,he⟩ := Elliptic.Specialize.good_exists s hp W hgood
  obtain ⟨X,hne,htor,hr⟩ := exists_formal W M (M.red.comp e.toPointHom)
  rw [total, map_sub, map_sum, map_zsmul, sub_eq_zero]
  refine trace_after_change P v hv hc M e he T ht
    (fun i => quotient W (u i) (hu.1 i)) (fun i => projection W (u i) (hu.1 i))
    (fun i => projection_degree W (u i) (hu.1 i)) X hne htor hr ?_
  simp only [projection_kills_iff]
  exact hu.unique (W := W) hne htor

#print axioms trace_of_one
#print axioms total_red

end PrimeTwists.Hecke
