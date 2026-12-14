import ECSeparable
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

/-!
# Supersingular targets with Legendre parameter

The degree bound will be a square, so the asymptotic parameter is the
radius on the space of maps. Counting labelled targets avoids separate
conventions at j = 0 and 1728.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] {p : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

abbrev Leg (t : K) : WeierstrassCurve K := freyCurve 1 (-t)
abbrev Targets (K : Type) [Field K] (p : ℕ) :=
  {t : K // (Leg t).IsElliptic ∧ (Leg t).IsSupersingular p}

instance targetIsElliptic (t : Targets K p) : (Leg t.val).IsElliptic := t.property.1

abbrev Maps (W V : WeierstrassCurve K) := Hom W.toAffine V.toAffine

abbrev degreeBall (W V : WeierstrassCurve K) (n : ℕ) :=
  {f : Maps W V // f.degree ≤ n ^ 2}

abbrev AtDegree (W : WeierstrassCurve K) (p d : ℕ) :=
  Σ t : Targets K p, {e : Isogeny W.toAffine (Leg t.val).toAffine // e.degree = d}

def polar (f g : Maps W V) : ℤ := ((f + g).degree : ℤ) - f.degree - g.degree

def gram {d : ℕ} (b : Module.Basis (Fin d) ℤ (Maps W V)) :
    Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => polar (b i) (b j)

end PrimeTwists.Elliptic.Mass
