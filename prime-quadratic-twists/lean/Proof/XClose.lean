import XBase
import ECCompose

/-!
# A closed cycle from an ideal of order four

The factorization of the action of each ideal element through an inclusion
isogeny is compatible with products of ideals. The fourfold composite
therefore divides the action of the generator of the principal fourth
power. Equality of degrees makes the remaining factor an isomorphism.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic Elliptic.Specialize Canonical TauCeti Isogeny WeierstrassCurve
open scoped NumberField WeierstrassCurve nonZeroDivisors

variable {K : Type} [Field K] {F : Domain} {ρ : 𝓞 F.K →+* K}


private def Factors (D : Family K F ρ) {i j : F.Pic}
    (e : Isogeny (D.W i).toAffine (D.W j).toAffine) (I : Ideal (𝓞 F.K)) : Prop :=
  ∀ z ∈ I, ∃ d : Hom (D.W j).toAffine (D.W i).toAffine,
    D.action i z = d.comp (Hom.ofIsogeny e)

private theorem ideal_step (D : Family K F ρ) (J : F.A) (hn : Ideal.absNorm J.val = 2)
    (i j : F.Pic) (h : i = ClassGroup.mk0 J * j) :
    ∃ e : Isogeny (D.W i).toAffine (D.W j).toAffine,
      (e.degree = 2 ∧ Intertwines (F := F) (D.action i) (D.action j) e) ∧
      Factors D e J.val := by
  obtain ⟨e,he,hi,hf⟩ := D.inclusion J j i h
  refine ⟨e, ⟨he.trans hn, hi⟩, fun z hz => ?_⟩
  by_cases hz0 : z = 0
  · exact ⟨0, by rw [hz0, map_zero, Hom.zero_comp]⟩
  obtain ⟨d,hd⟩ := hf z hz hz0
  exact ⟨Hom.ofIsogeny d, by rw [Hom.ofIsogeny_comp_ofIsogeny, hd]⟩

private theorem Factors.mul {D : Family K F ρ} {i j k : F.Pic}
    {e : Isogeny (D.W i).toAffine (D.W j).toAffine}
    {f : Isogeny (D.W j).toAffine (D.W k).toAffine} {I J : Ideal (𝓞 F.K)}
    (he : Factors D e I) (hf : Factors D f J)
    (hi : Intertwines (F := F) (D.action i) (D.action j) e) :
    Factors D (f.comp e) (I * J) := by
  intro z hz
  refine Submodule.mul_induction_on (C := fun z : 𝓞 F.K =>
    ∃ d : Hom (D.W k).toAffine (D.W i).toAffine,
      D.action i z = d.comp (Hom.ofIsogeny (f.comp e))) hz ?_ ?_
  · intro a ha b hb
    obtain ⟨u,hu⟩ := he a ha
    obtain ⟨v,hv⟩ := hf b hb
    refine ⟨u.comp v, ?_⟩
    rw [map_mul, Hom.mul_def, hu, Hom.comp_assoc, ← hi b, hv, Hom.comp_assoc,
      Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_assoc]
  · rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v, by rw [map_add, hu, hv, Hom.add_comp]⟩


/-- The four successive inclusions return the CM point to its negative
up to a degree-one isogeny. Each step still intertwines the two actions,
so the same level character propagates around the whole cycle. -/
theorem close_cycle [IsAlgClosed K] [de : DecidableEq K]
    (D : Family K F ρ) (hdisc : NumberField.discr F.K = -39)
    (J : F.A) (α : 𝓞 F.K) (hI : J.val ^ 4 = Ideal.span {α})
    (hn : Ideal.absNorm J.val = 2) (hi : orderOf (ClassGroup.mk0 J) = 4)
    (q : 𝓞 F.K →ₐ[ℤ] ZMod 11) (hq : q α = -1)
    (T : (D.W 1).toAffine.Point) (hT : Line (F := F) (D.action 1) q T) :
    let j := ClassGroup.mk0 J
    ∃ (e₁ : Isogeny (D.W 1).toAffine (D.W (j^3)).toAffine)
      (e₂ : Isogeny (D.W (j^3)).toAffine (D.W (j^2)).toAffine)
      (e₃ : Isogeny (D.W (j^2)).toAffine (D.W j).toAffine)
      (e₄ : Isogeny (D.W j).toAffine (D.W 1).toAffine)
      (d : Isogeny (D.W 1).toAffine (D.W 1).toAffine),
      (e₁.degree = 2 ∧ Intertwines (F := F) (D.action 1) (D.action (j^3)) e₁) ∧
      (e₂.degree = 2 ∧ Intertwines (F := F) (D.action (j^3)) (D.action (j^2)) e₂) ∧
      (e₃.degree = 2 ∧ Intertwines (F := F) (D.action (j^2)) (D.action j) e₃) ∧
      (e₄.degree = 2 ∧ Intertwines (F := F) (D.action j) (D.action 1) e₄) ∧
      d.degree = 1 ∧ (Hom.ofIsogeny d).pointMap
        ((Hom.ofIsogeny e₄).pointMap ((Hom.ofIsogeny e₃).pointMap
          ((Hom.ofIsogeny e₂).pointMap ((Hom.ofIsogeny e₁).pointMap T)))) = -T := by
  let j := ClassGroup.mk0 J
  have hj : j ^ 4 = 1 := by rw [← hi]; exact pow_orderOf_eq_one j
  obtain ⟨e₁,h₁,f₁⟩ := ideal_step D J hn 1 (j^3) (hj.symm.trans (pow_succ' j 3))
  obtain ⟨e₂,h₂,f₂⟩ := ideal_step D J hn (j^3) (j^2) (pow_succ' j 2)
  obtain ⟨e₃,h₃,f₃⟩ := ideal_step D J hn (j^2) j (sq j)
  obtain ⟨e₄,h₄,f₄⟩ := ideal_step D J hn j 1 (mul_one j).symm
  have hf := (f₁.mul f₂ h₁.2).mul (f₃.mul f₄ h₃.2) (h₁.2.trans h₂.2)
  have hp : α ∈ J.val ^ 4 := hI.symm ▸ Ideal.subset_span (Set.mem_singleton α)
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq, sq] at hp
  obtain ⟨u,hu⟩ := hf α hp
  have hc : 0 < F.c := by rw [Domain.c, hdisc]; decide
  have hnα : (D.action 1 α).degree = 16 := by
    rw [degree_norm (F := F) hc, ← hI, map_pow, hn]
    decide
  have hu1 : u.degree = 1 := by
    rw [hu, Hom.degree_comp, Hom.degree_ofIsogeny, degree_comp, degree_comp,
      degree_comp, h₁.1, h₂.1, h₃.1, h₄.1] at hnα
    omega
  rcases u.eq_zero_or_exists_ofIsogeny with h | ⟨d,rfl⟩
  · rw [h, Hom.degree_zero] at hu1
    contradiction
  refine ⟨e₁,e₂,e₃,e₄,d,h₁,h₂,h₃,h₄,(Hom.degree_ofIsogeny d).symm.trans hu1,?_⟩
  have ha := hT α (-1) (by simpa using hq)
  have hde : (fun a b : K => Classical.propDecidable (a = b)) = de := Subsingleton.elim _ _
  rw [hde] at ha
  simpa only [hu, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap, neg_one_zsmul] using ha

#print axioms close_cycle

end PrimeTwists.Marked11
