import ECReductions
import ECConjugate
import ECCompose

/-!
# Transport of CM families along degree-one isogenies

Conjugate each action and transport each ideal inclusion by the chosen
isomorphisms. The duals are inverse isogenies, so the factorization of every
nonzero element of the ideal is preserved.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Family

open Canonical TauCeti Isogeny
open scoped NumberField

variable {K : Type} [Field K] [IsAlgClosed K] {F : Canonical.Domain} {ρ : 𝓞 F.K →+* K}

/-- Change models in a CM family while preserving the tangent character and ideal data. -/
theorem transport (D : Family K F ρ) (V : F.Pic → WeierstrassCurve K)
    [∀ i, (V i).IsElliptic]
    (e : ∀ i, Isogeny (D.W i).toAffine (V i).toAffine) (he : ∀ i, (e i).degree = 1) :
    ∃ D' : Family K F ρ, (∀ i, D'.W i = V i) ∧
      ∀ i, ∃ φ : Isogeny (D.W i).toAffine (D'.W i).toAffine, φ.degree = 1 ∧
        Intertwines (F := F) (D.action i) (D'.action i) φ := by
  choose b hact htype using fun i => move_action (F := F) (D.action i) (e i) (he i)
  refine ⟨{ W := V, action := b, type := fun i => (htype i).trans (D.type i),
            inclusion := ?_ }, fun _ => rfl, fun i => ⟨e i, he i, hact i⟩⟩
  intro I i j hij
  obtain ⟨g, hg, hlin, hfac⟩ := D.inclusion I i j hij
  refine ⟨(e i).comp (g.comp (e j).dual), ?_,
    (((hact j).inverse (he j)).trans hlin).trans (hact i), ?_⟩
  · rw [degree_comp, degree_comp, degree_dual, he, he, one_mul, mul_one, hg]
  intro z hz hn
  obtain ⟨d, hd⟩ := hfac z hz hn
  refine ⟨(e j).comp (d.comp (e i).dual), ?_⟩
  simp only [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.dual_ofIsogeny, Hom.comp_assoc]
  rw [← Hom.comp_assoc (Hom.ofIsogeny (e i)).dual, Hom.dual_comp_self,
    Hom.degree_ofIsogeny, he, one_smul, Hom.id_comp,
    ← Hom.comp_assoc (Hom.ofIsogeny d), Hom.ofIsogeny_comp_ofIsogeny, ← hd,
    ← Hom.comp_assoc, ← hact j z, Hom.comp_assoc, Hom.comp_dual_self,
    Hom.degree_ofIsogeny, he, one_smul, Hom.comp_id]

#print axioms transport

end PrimeTwists.Elliptic.Family
