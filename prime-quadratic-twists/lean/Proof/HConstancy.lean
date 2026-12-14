import HComplexList
import HSurj
import HMarked
import HConstant

/-!
# Constancy on the full space of marked complex curves

Every marked curve admits a period model with the standard marking.
The comparison of quotient values then identifies its Hecke difference
with the difference on the upper half-plane. Algebraic abscissae force
this latter family of points to be constant.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Elliptic Elliptic.Specialize UpperHalfPlane TauCeti Isogeny
open scoped Classical UpperHalfPlane WeierstrassCurve

variable {B : ShortCurve} {n : ℕ}

/-- Realize the entire sum on a single standard marked period model. -/
theorem ctotal_eq_along (P : Parameter B n) (hn : n ≠ 0) (p : ℕ) [Fact p.Prime]
    (hc : p.Coprime n) (a : ℤ) (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (T : W.toAffine.Point) (ht : addOrderOf T = n)
    (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u) :
    ∃ τ : ℍ, ctotal P p a W T u hu = along P p a τ := by
  obtain ⟨L,e,he⟩ := period_model W
  have hT := preserved_order e (by rw [he]; exact Nat.coprime_one_left n) T ht
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom] at hT
  obtain ⟨τ,f,hf,hmark⟩ := marked_tau L _ hT hn
  have hd : (f.comp e).degree = 1 := by rw [degree_comp, hf, he, one_mul]
  have h : (f.comp e).toPointHom T = τ.periodPair.weierstrassPoint (1 / (n : ℂ)) := by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_comp_ofIsogeny,
      Hom.comp_pointMap, Hom.pointMap_ofIsogeny_eq_toPointHom,
      Hom.pointMap_ofIsogeny_eq_toPointHom, hmark]
  refine ⟨τ, ?_⟩
  rw [← ctotal_iso P p hc a (f.comp e) hd T ht u hu _ (period_directions p τ), h]
  exact ctotal_along P hn p hc a τ _ _

/-- A single point works for every equation, marking and list of directions. -/
theorem ctotal_constant (P : Parameter B n) (hn : n ≠ 0) (p : ℕ) [Fact p.Prime]
    (hc : p.Coprime n) (a : ℤ)
    (h : ∀ (W : WeierstrassCurve ℂ) (_h : W.IsElliptic) (T : W.toAffine.Point),
      addOrderOf T = n → ∀ (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u),
      IsAlgebraic ℚ (ctotal P p a W T u hu).xCoord) :
    ∃ R : (B.model⁄ℂ).toAffine.Point, ∀ (W : WeierstrassCurve ℂ) (_h : W.IsElliptic)
      (T : W.toAffine.Point), addOrderOf T = n →
      ∀ (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u), ctotal P p a W T u hu = R := by
  have ha (τ : ℍ) : IsAlgebraic ℚ (along P p a τ).xCoord := by
    rw [← ctotal_along P hn p hc a τ _ (period_directions p τ)]
    exact h _ inferInstance _ (atTau_order τ hn) _ _
  refine ⟨along P p a I, ?_⟩
  intro W hW T ht u hu
  obtain ⟨τ,hτ⟩ := ctotal_eq_along P hn p hc a W T ht u hu
  exact hτ.trans (along_constant P hn p a ha τ I)

#print axioms ctotal_eq_along
#print axioms ctotal_constant
end PrimeTwists.Hecke
