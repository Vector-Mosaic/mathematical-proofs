module

public import PrimeTwists.Class
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

@[expose] public section

/-!
# Canonical heights and the two analytic inputs at a rational elliptic curve

The height comes from the actual group of points on the curve after base
change to a number field. The derivative formula and the rank-zero/one
theorem are separate hypotheses. The latter concerns the actual group of
locally trivial classes at all places.
-/

noncomputable section
namespace PrimeTwists
open scoped ENat

abbrev Points (E : ShortCurve) (F : Type) [Field F] [CharZero F] :=
  (E.model.baseChange F).toAffine.Point

variable {F : Type} [Field F] [NumberField F] [DecidableEq F]

/-- Derive nontorsion from a height identity, including the zero case. -/
theorem height_criterion (B : ShortCurve) (Y : Points B F)
    (d c : ℂ) (hc : c ≠ 0) (h : d = c * (Y.canonicalHeight : ℂ)) :
    addOrderOf Y = 0 ↔ d ≠ 0 := by
  rw [h, addOrderOf_eq_zero_iff, ← Y.canonicalHeight_eq_zero_iff_isOfFinAddOrder]
  simp [hc]

/-- An algebraic genus point with its field of definition. Its height
is the canonical height on the actual elliptic curve. -/
structure GenusPoint (B : ShortCurve) where
  field : Type
  [isField : Field field]
  [numberField : NumberField field]
  [dec : DecidableEq field]
  point : Points B field

attribute [instance] GenusPoint.isField GenusPoint.numberField GenusPoint.dec

/-- The nonzero scalar allows for the height normalization. -/
def GenusPoint.HeightIdentity {B : ShortCurve} (Y : GenusPoint B) (d : ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ d = c * (Y.point.canonicalHeight : ℂ)

theorem GenusPoint.criterion {B : ShortCurve} {d : ℂ} (Y : GenusPoint B)
    (h : Y.HeightIdentity d) : addOrderOf Y.point = 0 ↔ d ≠ 0 := by
  obtain ⟨c,hc,he⟩ := h
  exact height_criterion _ Y.point d c hc he

/-- In the low-rank implication the Tate–Shafarevich group is the kernel
of all local restrictions, not an uninterpreted finiteness predicate. -/
def LowRank (L : ShortCurve → ℂ → ℂ) : Prop :=
  ∀ E : ShortCurve, Continues E (L E) → ∀ j : ℕ, j ≤ 1 → analyticOrderAt (L E) 1 = (j : ℕ∞) →
    Module.finrank ℤ E.model.toAffine.Point = j ∧ Finite E.model.sha

/-- Include the actual analytic continuation so the conclusion is
independent of any choice of a function with the right zero at 1. -/
def Ranks (E : ShortCurve) (j : ℕ) : Prop :=
  (∃ f : ℂ → ℂ, Continues E f ∧ analyticOrderAt f 1 = (j : ℕ∞)) ∧
    E.rank = (j : Cardinal) ∧ Finite E.model.sha

theorem LowRank.ranks {L : ShortCurve → ℂ → ℂ} (h : LowRank L) (E : ShortCurve)
    (hL : Continues E (L E)) (j : ℕ) (hj : j ≤ 1)
    (hr : analyticOrderAt (L E) 1 = (j : ℕ∞)) : Ranks E j := by
  obtain ⟨he, hsha⟩ := h E hL j hj hr
  exact ⟨⟨L E, hL, hr⟩, by rw [ShortCurve.rank, ← Module.finrank_eq_rank, he], hsha⟩

theorem Ranks.unique {E : ShortCurve} {j : ℕ} {f : ℂ → ℂ} (h : Ranks E j)
    (hf : Continues E f) : analyticOrderAt f 1 = (j : ℕ∞) := by
  obtain ⟨g, hg, he⟩ := h.1
  rwa [hf.unique hg]

theorem minimumRank_le (v : ℤ) : minimumRank v ≤ 1 := by unfold minimumRank; split <;> decide

#print axioms height_criterion
#print axioms GenusPoint.criterion
#print axioms LowRank.ranks
#print axioms Ranks.unique
end PrimeTwists
