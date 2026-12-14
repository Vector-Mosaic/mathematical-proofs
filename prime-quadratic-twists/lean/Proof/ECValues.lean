import ECGeometry
import ECDual

/-!
# Specialization of values on cyclic pairs

The reduction of a rational modular parametrization depends only on
the geometric isomorphism class of the pair and commutes with arithmetic
Frobenius. Extend this function by zero off points of exact order n.
The two laws below are enough. They say nothing about a class group.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {n p : ℕ} [Fact p.Prime] {s : Fibre B p}

structure Values (n : ℕ) (s : Fibre B p) where
  atPair : ∀ W : WeierstrassCurve s.field, [W.IsElliptic] → W.toAffine.Point → s.points
  generator : ∀ (W : WeierstrassCurve s.field) [W.IsElliptic] (T : W.toAffine.Point),
    addOrderOf T = n → ∀ k : ℕ, k.Coprime n → atPair W (k • T) = atPair W T
  iso : ∀ (V W : WeierstrassCurve s.field) [V.IsElliptic] [W.IsElliptic]
    (e : Isogeny V.toAffine W.toAffine), e.degree = 1 →
      ∀ T, atPair W ((Hom.ofIsogeny e).pointMap T) = atPair V T
  power : ∀ (W : WeierstrassCurve s.field) [W.IsElliptic] (T : W.toAffine.Point),
    s.F (atPair W T) = atPair (W.map (frobenius s.field p))
      ((Hom.ofIsogeny (relativeFrobeniusIsogeny p W.toAffine)).pointMap T)

namespace Values
variable (v : Values n s)
  {W V : WeierstrassCurve s.field} [W.IsElliptic] [V.IsElliptic]

/-- The value after an inseparable isogeny of degree p. -/
theorem after (φ : Isogeny V.toAffine W.toAffine)
    (h : ∃ e : Isogeny (V.toAffine.map (frobenius s.field p)) W.toAffine,
      e.degree = 1 ∧ φ = e.comp (relativeFrobeniusIsogeny p V.toAffine))
    (T : V.toAffine.Point) :
    s.F (v.atPair V T) = v.atPair W ((Hom.ofIsogeny φ).pointMap T) := by
  obtain ⟨e,he,rfl⟩ := h
  rw [v.power, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap]
  exact (v.iso _ W e he _).symm

/-- The dual goes in the direction of Frobenius. The scalar p on
the generator disappears because it is prime to the level. -/
theorem split (hc : p.Coprime n) (T : W.toAffine.Point) (ht : addOrderOf T = n)
    (U : V.toAffine.Point) (hu : addOrderOf U = n)
    (μ : Isogeny W.toAffine V.toAffine) (hm : μ.degree = p)
    (hs : Algebra.IsSeparable μ.fieldPullback.fieldRange W.toAffine.FunctionField)
    (hl : ∃ k : ℕ, k.Coprime n ∧ (Hom.ofIsogeny μ).pointMap T = k • U) :
    s.F (v.atPair V U) = v.atPair W T := by
  obtain ⟨k,hk,he⟩ := hl
  rw [← v.generator V U hu k hk, ← he, v.after μ.dual (dual_frobenius μ hm hs),
    pointMap_dual_pointMap, hm, v.generator W T ht p hc]

end Values
#print axioms Values.split
end PrimeTwists.Elliptic
