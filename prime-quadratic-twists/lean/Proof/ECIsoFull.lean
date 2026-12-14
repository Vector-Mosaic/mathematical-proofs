import ECIsoFullChange

/-!
# Fullness for isogenies over algebraically closed fields of characteristic zero

An arbitrary extension adds no torsion points. Thus a lifted isogeny's
kernel is already present over the smaller field. Quotient by that
subgroup using Vélu, then descend the degree-one change relating two
quotients with the same kernel. No algebraicity assumption is made on
the extension.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [CharZero K] [CharZero L] (f : K →+* L)
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

private theorem lift_kernel {U : WeierstrassCurve L} [U.IsElliptic]
    (φ : Isogeny (W.map f).toAffine U.toAffine) (Q : (W.map f).toAffine.Point)
    (hQ : φ.toPointHom Q = 0) : ∃ P : W.toAffine.Point, P.mapAlong f f.injective = Q := by
  have hs := sep_zero φ
  have ht : (φ.degree : ℤ) • Q = 0 := by
    rw [natCast_zsmul, ← pointMap_dual_pointMap φ, Hom.pointMap_ofIsogeny_eq_toPointHom φ,
      hQ, Hom.pointMap_zero]
  have hn : ((φ.degree : ℤ) : K) ≠ 0 := by exact_mod_cast φ.degree_ne_zero
  obtain ⟨P,hP⟩ := (W.torsionMapAlong_bijective f hn).surjective
    ⟨Q, ht⟩
  exact ⟨P.val, congrArg Subtype.val hP⟩

private theorem kernel_test {U U' : WeierstrassCurve L} [U.IsElliptic] [U'.IsElliptic]
    (φ : Isogeny (W.map f).toAffine U.toAffine) (ψ : Isogeny (W.map f).toAffine U'.toAffine)
    (h : ∀ P : W.toAffine.Point, φ.toPointHom (P.mapAlong f f.injective) = 0 ↔
      ψ.toPointHom (P.mapAlong f f.injective) = 0) : φ.ker = ψ.ker := by
  have hφ := sep_zero φ
  have hψ := sep_zero ψ
  apply SetLike.ext
  intro X
  obtain ⟨Q,rfl⟩ := (Point.equivBaseChangeSelf (W.map f).toAffine).surjective X
  rw [φ.mem_ker_iff_toPointHom_eq_zero, ψ.mem_ker_iff_toPointHom_eq_zero]
  constructor
  · intro hQ
    obtain ⟨P,rfl⟩ := lift_kernel f φ Q hQ
    exact (h P).mp hQ
  · intro hQ
    obtain ⟨P,rfl⟩ := lift_kernel f ψ Q hQ
    exact (h P).mpr hQ

theorem iso_full (φ : Isogeny (W.map f).toAffine (V.map f).toAffine) :
    ∃ ψ : Isogeny W.toAffine V.toAffine, ψ.map f = φ := by
  have hs := sep_zero φ
  let r : W.toAffine.Point →+ (W.map f).toAffine.Point :=
    AddMonoidHom.mk' (Point.mapAlong f f.injective) (Point.mapAlong_add f f.injective)
  let H := φ.toPointHom.ker.comap r
  have hfin : Finite H := by
    let j : H → φ.toPointHom.ker := fun x => ⟨r x.val, x.property⟩
    refine Finite.of_injective j fun x y h => Subtype.ext ?_
    exact Point.mapAlong_injective f f.injective
      (congrArg (fun z : φ.toPointHom.ker => z.val) h)
  let e := Point.equivBaseChangeSelf W.toAffine
  let J := H.map e.toAddMonoidHom
  have : Finite J := Finite.of_equiv H (H.equivMapOfInjective _ e.injective).toEquiv
  let U := veluCurve W.toAffine J
  let q : Isogeny W.toAffine U.toAffine := veluIsogeny W.toAffine J
  have hq := sep_zero q
  have hq' := sep_zero (q.map f)
  have hk : (q.map f).ker = φ.ker := by
    apply kernel_test (W := W) f
    intro P
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_map, Hom.pointMap_map,
      Hom.pointMap_ofIsogeny_eq_toPointHom]
    rw [← Point.mapAlong_zero (W := U) f f.injective,
      (Point.mapAlong_injective (W := U) f f.injective).eq_iff,
      ← q.mem_ker_iff_toPointHom_eq_zero]
    rw [show q.ker = J from ker_veluIsogeny W.toAffine J]
    change e P ∈ H.map e.toAddMonoidHom ↔ _
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  obtain ⟨C,⟨hC,h⟩,-⟩ := existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
    (q.map f).card_ker_eq_degree φ.card_ker_eq_degree hk
  obtain ⟨ψ,hψ⟩ := change_full (W := U) (V := V) f C hC
  exact ⟨ψ.comp q, by rw [Isogeny.comp_map, hψ]; exact h⟩

#print axioms iso_full
end PrimeTwists.Elliptic.Specialize
