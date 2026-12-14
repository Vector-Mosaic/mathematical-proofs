import XStep
import XLift

/-!
# The CM family gives vertices and edges over the prime field

The level character fixes the marked point under the chosen degree-103
endomorphism. For a compatible two-isogeny the same endomorphism fixes
the unique nonzero kernel point, so its normalized coordinate descends
as well. This supplies the parameter of the edge over the prime field.
-/

noncomputable section
namespace PrimeTwists.Marked11

open Elliptic Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {K : Type} [Field K] [IsAlgClosed K] [CharP K 103]
  {F : Domain} {ρ : 𝓞 F.K →+* K}

private theorem fixed_kernel {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
    (a : 𝓞 F.K →+* Endo W) (b : 𝓞 F.K →+* Endo V)
    (π : 𝓞 F.K) (hd : (a π).degree = 103)
    (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 2)
    (hinter : Intertwines (F := F) a b e) :
    ∃ H : W.toAffine.Point, H ≠ 0 ∧ (Hom.ofIsogeny e).pointMap H = 0 ∧
      (a π).pointMap H = H := by
  have hs := sep_degree (p := 103) e (by rw [he]; decide)
  have hu := (Nat.card_eq_two_iff' (0 : e.toPointHom.ker)).mp
    (e.card_ker_toPointHom_eq_degree.trans he)
  obtain ⟨U, hU⟩ := hu.exists
  let H := U.val
  have hn : H ≠ 0 := fun hz => hU (Subtype.ext hz)
  have hk : (Hom.ofIsogeny e).pointMap H = 0 := by
    rw [Hom.pointMap_ofIsogeny_eq_toPointHom]
    exact U.property
  have h₂ : (2 : ℕ) • H = 0 := by
    rw [← he, ← pointMap_dual_pointMap e, hk, Hom.pointMap_zero]
  have hk' : e.toPointHom ((a π).pointMap H) = 0 := by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.comp_pointMap, ← hinter π,
      Hom.comp_pointMap, hk, Hom.pointMap_zero]
  have hn' : (a π).pointMap H ≠ 0 := by
    intro hz
    rcases (a π).eq_zero_or_exists_ofIsogeny with h | ⟨d, h⟩
    · rw [h, Hom.degree_zero] at hd
      contradiction
    rw [h, Hom.degree_ofIsogeny] at hd
    rw [h] at hz
    have hdual := pointMap_dual_pointMap d H
    rw [hz, Hom.pointMap_zero, hd, show (103 : ℕ) = 51 * 2 + 1 by decide, add_smul,
      mul_smul, h₂, smul_zero, one_smul, zero_add] at hdual
    exact hn hdual.symm
  have heq : (⟨(a π).pointMap H, hk'⟩ : e.toPointHom.ker) = U :=
    hu.unique (fun h => hn' (congrArg Subtype.val h)) hU
  exact ⟨H, hn, hk, congrArg Subtype.val heq⟩

variable [Algebra R K] (D : Family K F ρ) (hc : 0 < F.c)
  (π : 𝓞 F.K) (hdeg : Ideal.absNorm (Ideal.span {π}) = 103) (hρ : ρ π = 0)
  (q : 𝓞 F.K →ₐ[ℤ] ZMod 11) (hq : q π = 1)

include hc hdeg hρ hq

theorem has_vertex (i : F.Pic) (T : (D.W i).toAffine.Point)
    (ht : addOrderOf T = 11) (hl : Line (F := F) (D.action i) q T) :
    ∃ A : Vertex, mark T = vertex K A := by
  have hd := (degree_norm (F := F) hc (D.action i) π).trans hdeg
  have hπ : tangent (D.W i) (D.action i π) = 0 := (DFunLike.congr_fun (D.type i) π).trans hρ
  have hfix : (D.action i π).pointMap T = T := by
    simpa using hl π 1 (by simpa using hq)
  obtain ⟨a, b, hab⟩ := mark_lift (D.action i π) hd hπ T ht hfix
  exact ⟨(a, b), hab⟩

theorem has_edge {i j : F.Pic} (e : Isogeny (D.W i).toAffine (D.W j).toAffine)
    (he : e.degree = 2) (hinter : Intertwines (F := F) (D.action i) (D.action j) e)
    (T : (D.W i).toAffine.Point) (ht : addOrderOf T = 11) (hl : Line (F := F) (D.action i) q T)
    {A B : Vertex} (hA : mark T = vertex K A)
    (hB : mark ((Hom.ofIsogeny e).pointMap T) = vertex K B) : edge A B := by
  have hd := (degree_norm (F := F) hc (D.action i) π).trans hdeg
  have hπ : tangent (D.W i) (D.action i π) = 0 := (DFunLike.congr_fun (D.type i) π).trans hρ
  have hfix : (D.action i π).pointMap T = T := by
    simpa using hl π 1 (by simpa using hq)
  obtain ⟨H, hH, hk, hfixH⟩ := fixed_kernel (F := F) (D.action i) (D.action j) π hd e he hinter
  obtain ⟨r, hr⟩ := ratio_lift (D.action i π) hd hπ T ht hfix H hH hfixH
  have h₂ : (2 : K) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, CharP.cast_eq_zero_iff K 103]
    decide
  obtain ⟨hpoly, hstep⟩ := mark_step_hom h₂ e he H hH hk T ht
  refine edge_lift K r ?_ ?_
  · rw [← hA, ← hr]
    exact hpoly
  · rw [← hA, ← hr, ← hstep, hB]

#print axioms has_vertex
#print axioms has_edge

end PrimeTwists.Marked11
