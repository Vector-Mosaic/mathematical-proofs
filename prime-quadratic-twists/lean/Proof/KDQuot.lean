import KDQuotGood
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point

/-!
# Quotients by an isogeny kernel specializing to the origin

For a degree-q isogeny over the algebraic closure, suppose all kernel
points reduce to zero. A single good target equation identifies the
images of all points that stay affine with relative Frobenius up to
negation. The sign is allowed to depend on the point.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open Elliptic.Specialize
open scoped Classical WeierstrassCurve

namespace Quotient

variable {L : Type} [Field L]

private theorem transport {W : WeierstrassCurve.Affine L} [W.IsElliptic]
    {f g : L →+* L} (h : f = g) (φ : Isogeny W (W.map g)) (P : W.Point)
    (hp : (Hom.ofIsogeny (congrArg W.map h.symm ▸ φ :
      Isogeny W (W.map f))).pointMap P = P.mapAlong f f.injective) :
    (Hom.ofIsogeny φ).pointMap P = P.mapAlong g g.injective := by
  subst f
  exact hp

private theorem relative_point (q : ℕ) [ExpChar L q]
    (W : WeierstrassCurve L) [W.IsElliptic] (P : W.toAffine.Point) :
    (Hom.ofIsogeny (relativeFrobeniusIsogeny q W.toAffine)).pointMap P =
      P.mapAlong (frobenius L q) (frobenius L q).injective := by
  have h := pointMap_iterateRelativeFrobeniusIsogeny q W.toAffine 1 P
  rw [iterateRelativeFrobeniusIsogeny_one] at h
  exact transport (W := W.toAffine) (iterateFrobenius_one (R := L) q)
    (relativeFrobeniusIsogeny q W.toAffine) P h

private theorem up_to_sign (q : ℕ) [ExpChar L q]
    {W V : WeierstrassCurve L} [W.IsElliptic] (he : V = W.map (frobenius L q))
    (P : W.toAffine.Point) (Q : V.toAffine.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (hx : Q.xCoord = P.xCoord ^ q) :
    let X := (AddEquiv.cast (M := fun A : WeierstrassCurve L ↦ A.toAffine.Point) he) Q
    let Y := (Hom.ofIsogeny (relativeFrobeniusIsogeny q W.toAffine)).pointMap P
    X = Y ∨ X = -Y := by
  subst V
  dsimp only
  rw [relative_point]
  have hn : P.mapAlong (frobenius L q) (frobenius L q).injective ≠ 0 :=
    fun h ↦ hp (Point.mapAlong_injective _ _ (h.trans (Point.mapAlong_zero _ _).symm))
  exact Point.eq_or_eq_neg_of_xCoord_eq hq hn (by
    rw [Point.xCoord_mapAlong, frobenius_def]
    exact hx)

end Quotient

variable {B : ShortCurve} {q : ℕ} [Fact q.Prime] {s : Fibre B q}

/-- One good quotient model realizes Frobenius on each nonzero reduction
up to negation. The source equation can be any good Weierstrass model. -/
theorem frobenius_quotient (M : Good s) {V : WeierstrassCurve Tate.K} [V.IsElliptic]
    (φ : Isogeny M.W.toAffine V.toAffine) (hd : φ.degree = q)
    (hk : ∀ T, φ.toPointHom T = 0 → M.red T = 0) :
    ∃ (N : Good s) (e : Isogeny V.toAffine N.W.toAffine)
      (he : N.bar = M.bar.map (frobenius s.field q)),
      e.degree = 1 ∧ ∀ P, M.red P ≠ 0 →
        let Q := (AddEquiv.cast (M := fun W : WeierstrassCurve s.field ↦ W.toAffine.Point) he)
          (N.red (e.toPointHom (φ.toPointHom P)))
        let R := (Hom.ofIsogeny (relativeFrobeniusIsogeny q M.bar.toAffine)).pointMap (M.red P)
        Q = R ∨ Q = -R := by
  obtain ⟨N, e, he, hb, hr⟩ := Quotient.good M φ hd hk
  refine ⟨N, e, hb, he, ?_⟩
  intro P hp
  exact Quotient.up_to_sign q hb (M.red P) _ hp (hr P hp).1 (hr P hp).2

#print axioms frobenius_quotient

end PrimeTwists.Descent
