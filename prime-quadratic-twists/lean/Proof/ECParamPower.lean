import ECCharts
import ECValueLift

/-!
# Frobenius compatibility of the parametrization

Relative Frobenius carries the coefficients and coordinates by the
field Frobenius. The integral chart polynomials commute with the same
operation, so every nonzero chart represents the conjugate value.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

private theorem transport {K : Type} [Field K] {V : WeierstrassCurve.Affine K} [V.IsElliptic]
    {f g : K →+* K} (he : f = g) (e : Isogeny V (V.map g))
    (P : V.Point)
    (h : (Hom.ofIsogeny (congrArg V.map he.symm ▸ e :
      Isogeny V (V.map f))).pointMap P = P.mapAlong f f.injective) :
    (Hom.ofIsogeny e).pointMap P = P.mapAlong g g.injective := by
  subst f
  exact h

private theorem point_power {K : Type} [Field K] (p : ℕ) [ExpChar K p]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : W.toAffine.Point) :
    (Hom.ofIsogeny (relativeFrobeniusIsogeny p W.toAffine)).pointMap T =
      T.mapAlong (frobenius K p) (frobenius K p).injective := by
  have h := pointMap_iterateRelativeFrobeniusIsogeny p W.toAffine 1 T
  refine transport (V := W.toAffine) (iterateFrobenius_one (R := K) p) (relativeFrobeniusIsogeny p W.toAffine) T ?_
  rw [iterateRelativeFrobeniusIsogeny_one] at h
  exact h

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] (s : Fibre B p) {S : Set Chart}
    (W : WeierstrassCurve s.field) [W.IsElliptic] (T : W.toAffine.Point)

theorem order_power :
    addOrderOf ((Hom.ofIsogeny (relativeFrobeniusIsogeny p W.toAffine)).pointMap T) =
      addOrderOf T := by
  rw [point_power]
  let f := frobenius s.field p
  let g : W.toAffine.Point →+ (W.map f).toAffine.Point :=
    AddMonoidHom.mk' (Point.mapAlong f f.injective) (Point.mapAlong_add f f.injective)
  exact addOrderOf_injective g (Point.mapAlong_injective f f.injective) T

theorem shows_power (P : s.points) (h : Shows S W T P) :
    Shows S (W.map (frobenius s.field p))
      ((Hom.ofIsogeny (relativeFrobeniusIsogeny p W.toAffine)).pointMap T) (s.F P) := by
  rw [point_power]
  intro c hc
  rw [← map_tuple, ← map_triple, map_nonzero, frobenius_iff]
  exact h c hc

#print axioms order_power
#print axioms shows_power

end PrimeTwists.Elliptic.Specialize
