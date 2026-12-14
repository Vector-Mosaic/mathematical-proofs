import HDirections

/-!
# Complex quotient values and their independence of generators

A degree-p isogeny killing a chosen generator factors through the corresponding
Vélu projection by an isomorphism. A change of marked curve permutes the
directions, so the sum is independent of their ordering and generators.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic Elliptic.Specialize TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n p : ℕ}

/-- Transport a complete list of cyclic directions through an injection.
Only the target needs the cardinality theorem for elliptic p-torsion. -/
theorem Directions.permutation [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {V : WeierstrassCurve K} [V.IsElliptic]
    {u : Fin (p+1) → G} (hu : Directions p u)
    {v : Fin (p+1) → V.toAffine.Point} (hv : Directions p v)
    (e : G →+ V.toAffine.Point) (he : Function.Injective e) :
    ∃ f : Equiv.Perm (Fin (p+1)), ∀ i, e (u i) ∈ AddSubgroup.zmultiples (v (f i)) := by
  have hne (i) : e (u i) ≠ 0 := by
    intro hz
    have h0 := he (hz.trans (map_zero e).symm)
    exact hp.out.ne_one ((hu.1 i).symm.trans (by rw [h0, addOrderOf_zero]))
  have ht (i) : p • e (u i) = 0 := by rw [← map_nsmul, hu.killed, map_zero]
  choose f hf using fun i => (hv.unique (W := V) (hne i) (ht i)).exists
  have hi : Function.Injective f := by
    intro i j hij
    have hm := hf i
    rw [hij, ← hv.generates (hne j) (hf j)] at hm
    obtain ⟨k,hk⟩ := hm
    by_contra hn
    exact hu.not_mem hn ⟨k, he (by rwa [map_zsmul])⟩
  exact ⟨Equiv.ofBijective f (hi.bijective_of_nat_card_le le_rfl), hf⟩

variable {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]

private theorem comp_point {S : WeierstrassCurve ℂ} [S.IsElliptic]
    (g : Isogeny V.toAffine S.toAffine) (f : Isogeny W.toAffine V.toAffine)
    (T : W.toAffine.Point) :
    (g.comp f).toPointHom T = g.toPointHom (f.toPointHom T) := by
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_comp_ofIsogeny,
    Hom.comp_pointMap, Hom.pointMap_ofIsogeny_eq_toPointHom,
    Hom.pointMap_ofIsogeny_eq_toPointHom]

private theorem injective_point (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1) :
    Function.Injective e.toPointHom := by
  have h (X : W.toAffine.Point) : e.dual.toPointHom (e.toPointHom X) = X := by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
      pointMap_dual_pointMap, he, one_smul]
  exact Function.LeftInverse.injective h

/-- The marked quotient value depends only on the cyclic subgroup killed
by the degree-p isogeny. -/
theorem complex_quotient_eq (P : Parameter B n) [hp : Fact p.Prime] (hc : p.Coprime n)
    (T : W.toAffine.Point) (ht : addOrderOf T = n)
    (U : W.toAffine.Point) (hU : addOrderOf U = p)
    (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = p) (hk : φ.toPointHom U = 0) :
    P.value (quotient W U hU) ((projection W U hU).toPointHom T) = P.value V (φ.toPointHom T) := by
  let := cyclic_finite W U hU
  have hle : cyclic W U ≤ φ.ker :=
    AddSubgroup.zmultiples_le.mpr ((φ.mem_ker_iff_toPointHom_eq_zero U).mpr hk)
  obtain ⟨e,he,-⟩ := (existsUnique_comp_veluIsogeny_eq_iff_le_ker W.toAffine
    (cyclic W U) φ).mpr hle
  have hd' : e.degree = 1 := by
    have h := congrArg Isogeny.degree he
    rw [degree_comp, degree_veluIsogeny, cyclic_card, hU, hd] at h
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (h.trans (one_mul p).symm)
  have hu := preserved_order (projection W U hU) (by rw [projection_degree]; exact hc) T ht
  let e' : Isogeny (quotient W U hU).toAffine V.toAffine := e
  have he' : e'.comp (projection W U hU) = φ := he
  have h := P.iso (quotient W U hU) V e' hd' _ hu
  rw [← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, he',
    Hom.pointMap_ofIsogeny_eq_toPointHom, Hom.pointMap_ofIsogeny_eq_toPointHom] at h
  exact h.symm

/-- Both lists of generators may be chosen independently. The isomorphism
needs only to carry the marked point to the new marking. -/
theorem ctotal_iso (P : Parameter B n) (p : ℕ) [Fact p.Prime] (hc : p.Coprime n) (a : ℤ)
    (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1)
    (T : W.toAffine.Point) (ht : addOrderOf T = n)
    (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u)
    (v : Fin (p+1) → V.toAffine.Point) (hv : Directions p v) :
    ctotal P p a V (e.toPointHom T) v hv = ctotal P p a W T u hu := by
  obtain ⟨f,hf⟩ := hu.permutation (V := V) hv e.toPointHom (injective_point e he)
  have h := P.iso W V e he T ht
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom] at h
  rw [ctotal, ctotal, h]
  apply congrArg (fun z => z - a • P.value W T)
  symm
  refine Fintype.sum_equiv f _ _ fun i => ?_
  let ψ := projection V (v (f i)) (hv.1 (f i))
  have hd : (ψ.comp e).degree = p := by
    rw [degree_comp, he, mul_one]
    exact projection_degree V _ _
  have hk : (ψ.comp e).toPointHom (u i) = 0 := by
    rw [comp_point]
    exact (projection_kills_iff V _ _ _).mpr (hf i)
  have hi := complex_quotient_eq P hc T ht (u i) (hu.1 i) (ψ.comp e) hd hk
  rw [comp_point] at hi
  exact hi

/-- Changing only the generators or their ordering leaves the sum unchanged. -/
theorem ctotal_congr (P : Parameter B n) (p : ℕ) [Fact p.Prime] (hc : p.Coprime n) (a : ℤ)
    (T : W.toAffine.Point) (ht : addOrderOf T = n)
    (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u)
    (v : Fin (p+1) → W.toAffine.Point) (hv : Directions p v) :
    ctotal P p a W T u hu = ctotal P p a W T v hv := by
  have h := ctotal_iso P p hc a (Isogeny.id W.toAffine) (degree_id _) T ht v hv u hu
  rwa [toPointHom_id, AddMonoidHom.id_apply] at h

#print axioms Directions.permutation
#print axioms complex_quotient_eq
#print axioms ctotal_iso
#print axioms ctotal_congr
end PrimeTwists.Hecke
