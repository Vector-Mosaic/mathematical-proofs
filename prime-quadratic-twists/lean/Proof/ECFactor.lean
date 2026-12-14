import ECBase

/-!
# Divisibility of endomorphisms detected on torsion

For a separable isogeny, killing the torsion gives a kernel inclusion and hence
a factorization through multiplication by the torsion modulus. If the pullback
of the invariant differential is zero, subtracting that multiplication map
gives a separable isogeny with the same action on torsion.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve
variable {F : Type} [Field F] [DecidableEq F] [IsAlgClosed F]
  {W : WeierstrassCurve F} [W.IsElliptic] {r : ℕ}

private theorem factor_separable (hr : (r : F) ≠ 0) (x : Endo W) (hx : x ≠ 0)
    (hs : Algebra.IsSeparable (Hom.toIsogeny hx).fieldPullback.fieldRange
      W.toAffine.FunctionField) (he : x.torsionLinearMap r = 0) :
    ∃ y : Endo W, x = r • y := by
  have hchar : ((r : ℤ) : F) ≠ 0 := by simpa using hr
  have hψ := psiFunctionField_ne_zero W.toAffine hchar
  have hc := card_ker_mulByIntIsogeny_eq_degree W.toAffine (hn := hψ) hchar
  have hk : (mulByIntIsogeny W.toAffine hψ).ker ≤ (Hom.toIsogeny hx).ker := by
    intro Q hQ
    obtain ⟨P, rfl⟩ := (Point.equivBaseChangeSelf W.toAffine).surjective Q
    rw [mem_ker_mulByIntIsogeny_iff, ← map_zsmul, map_eq_zero_iff _
      (Point.equivBaseChangeSelf W.toAffine).injective] at hQ
    rw [mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
      Hom.ofIsogeny_toIsogeny]
    let T : Tor W r := ⟨P, (Submodule.mem_torsionBy_iff _ _).mpr hQ⟩
    have h := x.torsionLinearMap_apply r T
    rw [he, LinearMap.zero_apply] at h
    exact h.symm
  obtain ⟨y, hy, -⟩ := (existsUnique_comp_eq_iff_ker_le hc (Hom.toIsogeny hx)).mpr hk
  refine ⟨Hom.ofIsogeny y, ?_⟩
  have h := congrArg Hom.ofIsogeny hy
  rw [Hom.ofIsogeny_toIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny,
    ofIsogeny_mulByIntIsogeny, Hom.comp_zsmul, Hom.comp_id, natCast_zsmul] at h
  exact h.symm

/-- An endomorphism acting trivially on the full geometric r-torsion
is an r-fold multiple in the endomorphism ring. -/
theorem factor [Fact r.Prime] (hr : (r : F) ≠ 0) (x : Endo W)
    (he : x.torsionLinearMap r = 0) : ∃ y : Endo W, x = r • y := by
  by_cases hω : x.pullbackDifferential W.toAffine.invariantDifferential = 0
  · have hchar : ((r : ℤ) : F) ≠ 0 := by simpa using hr
    have hx := Hom.zsmul_sub_zsmul_id_ne_zero_of_pullbackDifferential_eq_zero
      hω 1 r hchar
    have hs := (Hom.isSeparable_toIsogeny_zsmul_sub_zsmul_id_iff_of_pullbackDifferential_eq_zero
      hω 1 r hx).mpr hchar
    have hT : ((1 : ℤ) • x - (r : ℤ) • Hom.id W.toAffine).torsionLinearMap r = 0 := by
      rw [one_smul, natCast_zsmul, Hom.torsionLinearMap_sub, he, Hom.torsionLinearMap_nsmul,
        ZModModule.char_nsmul_eq_zero, sub_zero]
    obtain ⟨y, hy⟩ := factor_separable hr _ hx hs hT
    rw [one_smul, natCast_zsmul, sub_eq_iff_eq_add] at hy
    exact ⟨y + Hom.id W.toAffine, by rw [smul_add, ← hy]⟩
  have hx : x ≠ 0 := fun h => hω (by rw [h, Hom.pullbackDifferential_zero, LinearMap.zero_apply])
  refine factor_separable hr x hx ?_ he
  rw [isSeparable_iff_pullbackDifferential_ne_zero, ← Hom.pullbackDifferential_ofIsogeny,
    Hom.ofIsogeny_toIsogeny]
  exact hω

#print axioms factor
end PrimeTwists.Elliptic
