import PrimeTwists.Fibre
import ECMultiplier
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Exhaustive

/-!
# Good models over the algebraic closure at one place
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}

structure Good (s : Fibre B p) where
  W : WeierstrassCurve Tate.K
  [ell : W.IsElliptic]
  [integ : W.IsIntegral s.v.valuationSubring]
  [smooth : (integralModel s.v.valuationSubring W).IsElliptic]

attribute [instance] Good.ell Good.integ Good.smooth

namespace Good

variable (M N : Good s)

abbrev bar := (integralModel s.v.valuationSubring M.W).map (residue _)

instance : M.bar.IsElliptic := by unfold bar; infer_instance

abbrev up := M.W.toAffine.Point
abbrev down := M.bar.toAffine.Point
abbrev red : M.up →+ M.down := Point.reductionHom s.v
abbrev Map := Hom M.W.toAffine N.W.toAffine
abbrev Small := Hom M.bar.toAffine N.bar.toAffine
abbrev Iso := Isogeny M.W.toAffine N.W.toAffine
abbrev SmallIso := Isogeny M.bar.toAffine N.bar.toAffine

end Good

end PrimeTwists.Elliptic.Specialize
