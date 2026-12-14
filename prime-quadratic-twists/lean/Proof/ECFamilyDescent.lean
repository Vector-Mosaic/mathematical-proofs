import ECFamilyMap
import ECFamilyIso
import ECIsoFull

/-!
# Descent of CM families

Over algebraically closed fields of characteristic zero, base change
is bijective on endomorphisms. The action descends through this ring
equivalence. Fullness on isogenies also descends the inclusion maps
and the factorizations through them.
-/

namespace PrimeTwists.Elliptic.Family
open TauCeti Isogeny Specialize
open scoped NumberField

variable {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
  [CharZero K] [CharZero L] {F : Canonical.Domain} {ρ : 𝓞 F.K →+* K} (f : K →+* L)

private theorem endo_bijective (W : WeierstrassCurve K) [W.IsElliptic] :
    Function.Bijective (Hom.mapRingHom (W₁ := W.toAffine) f) := by
  refine ⟨Hom.map_injective f, ?_⟩
  intro x
  rcases x.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ,rfl⟩
  · exact ⟨0, map_zero _⟩
  obtain ⟨ψ,hψ⟩ := iso_full (W := W) (V := W) f φ
  exact ⟨Hom.ofIsogeny ψ, by rw [Hom.mapRingHom_apply, Hom.ofIsogeny_map, hψ]⟩

private theorem descend_on_models (D : Family L F (f.comp ρ))
    (W : F.Pic → WeierstrassCurve K) [∀ i, (W i).IsElliptic]
    (hW : ∀ i, D.W i = (W i).map f) : ∃ A : Family K F ρ, A.base f = D := by
  obtain @⟨V,hV,b,ht,hI⟩ := D
  change ∀ i, V i = (W i).map f at hW
  have heq := funext hW
  subst V
  let e (i : F.Pic) := RingEquiv.ofBijective _ (endo_bijective f (W i))
  let a (i : F.Pic) : 𝓞 F.K →+* Endo (W i) := (e i).symm.toRingHom.comp (b i)
  have ha (i : F.Pic) (z : 𝓞 F.K) : (a i z).map f = b i z := (e i).apply_symm_apply _
  refine ⟨{ W := W, action := a, type := ?_, inclusion := ?_ }, ?_⟩
  · intro i
    apply RingHom.ext
    intro z
    apply f.injective
    change f (tangent (W i) (a i z)) = f (ρ z)
    rw [← tangent_map, ha]
    exact DFunLike.congr_fun (ht i) z
  · intro I i j hij
    obtain ⟨φ,hφ,hlin,hfac⟩ := hI I i j hij
    obtain ⟨ψ,hψ⟩ := iso_full (W := W j) (V := W i) f φ
    refine ⟨ψ, ?_, ?_, ?_⟩
    · rw [← ψ.degree_map f, hψ, hφ]
    · intro z
      apply (Hom.map_injective f)
      dsimp only
      rw [Hom.comp_map, Hom.comp_map, ha, ha, Hom.ofIsogeny_map, hψ]
      exact hlin z
    · intro z hz hn
      obtain ⟨d,hd⟩ := hfac z hz hn
      obtain ⟨c,hc⟩ := iso_full (W := W i) (V := W j) f d
      refine ⟨c, Hom.map_injective f ?_⟩
      dsimp only
      rw [ha, hd, Hom.ofIsogeny_map, Isogeny.comp_map, hc, hψ]
  · unfold base
    congr 1
    funext i
    exact RingHom.ext (ha i)

/-- Models of all curves over the smaller field suffice to descend the entire CM family. -/
theorem descend (D : Family L F (f.comp ρ)) (W : F.Pic → WeierstrassCurve K)
    [∀ i, (W i).IsElliptic]
    (e : ∀ i, Isogeny (D.W i).toAffine ((W i).map f).toAffine)
    (he : ∀ i, (e i).degree = 1) :
    ∃ A : Family K F ρ, ∀ i, ∃ φ : Isogeny (D.W i).toAffine ((A.base f).W i).toAffine,
      φ.degree = 1 ∧ Intertwines (F := F) (D.action i) ((A.base f).action i) φ := by
  obtain ⟨D',hW,hφ⟩ := D.transport (fun i => (W i).map f) e he
  obtain ⟨A,hA⟩ := descend_on_models f D' W hW
  exact ⟨A, hA.symm ▸ hφ⟩

#print axioms descend
end PrimeTwists.Elliptic.Family
