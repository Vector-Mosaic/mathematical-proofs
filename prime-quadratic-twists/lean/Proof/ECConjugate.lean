import ECIdealData

/-!
# Transport of CM actions by degree-one isogenies

Conjugation by the isogeny and its dual preserves the tangent character.
On invariant differentials the two changes of coordinates cancel, including
in positive characteristic.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny WeierstrassCurve.Affine
open scoped NumberField

/-- A degree-one isogeny transports a CM action with its given tangent character. -/
theorem move_action {K : Type} [Field K] [IsAlgClosed K] {F : Domain}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
    (a : 𝓞 F.K →+* Endo W) (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1) :
    ∃ b : 𝓞 F.K →+* Endo V, Intertwines (F := F) a b e ∧
      (tangent V).comp b = (tangent W).comp a := by
  let f := Hom.ofIsogeny e
  have hd : f.degree = 1 := (Hom.degree_ofIsogeny e).trans he
  have hi : f.dual.comp f = Hom.id W.toAffine := by
    rw [Hom.dual_comp_self, hd, one_smul]
  have hj : f.comp f.dual = Hom.id V.toAffine := by
    rw [Hom.comp_dual_self, hd, one_smul]
  let conj : Endo W →+* Endo V := {
    toFun x := f.comp (x.comp f.dual)
    map_one' := by rw [Hom.one_def, Hom.id_comp, hj, Hom.one_def]
    map_mul' x y := by
      simp only [Hom.mul_def, Hom.comp_assoc]
      rw [← Hom.comp_assoc f.dual f, hi, Hom.id_comp]
    map_zero' := by rw [Hom.zero_comp, Hom.comp_zero]
    map_add' x y := by rw [Hom.add_comp, Hom.comp_add] }
  refine ⟨conj.comp a, ?_, ?_⟩
  · intro z
    change (f.comp ((a z).comp f.dual)).comp f = f.comp (a z)
    rw [Hom.comp_assoc, Hom.comp_assoc, hi, Hom.comp_id]
  · obtain ⟨c, hc⟩ := f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.exists
    ext z
    change tangent V (conj (a z)) = tangent W (a z)
    apply (conj (a z)).existsUnique_pullbackDifferential_invariantDifferential_eq_smul.unique
      (tangent_spec V _)
    change (f.comp ((a z).comp f.dual)).pullbackDifferential _ = _
    rw [Hom.pullbackDifferential_comp, LinearMap.comp_apply, Hom.pullbackDifferential_comp,
      LinearMap.comp_apply, hc, map_smul, tangent_spec W (a z), smul_comm c, map_smul, ← hc,
      ← LinearMap.comp_apply, ← Hom.pullbackDifferential_comp, hj,
      Hom.pullbackDifferential_id, LinearMap.id_apply]

#print axioms move_action

end PrimeTwists.Elliptic
