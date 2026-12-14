import TestWitness
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Isogeny.Sha
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Finiteness under passage to the short twist

The same rational change of variables used on points defines an isogeny.
This allows finiteness to pass to the full Shafarevich–Tate group with
conditions at all places.
-/

noncomputable section
namespace PrimeTwists
open TauCeti.Isogeny

theorem general_twist_finite_sha (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (d : ℚ) (hd : d ≠ 0) :
    Finite (W.quadraticTwistOf 0 (-d)).sha ↔
      Finite ((ShortCurve.ofWeierstrass W).twist d hd).model.sha := by
  have := general_twist_elliptic W d hd
  let φ := variableChangeIsogeny (generalTwistChange W d) (general_twist_model W d hd)
  exact Hom.finite_sha_iff (Hom.ofIsogeny φ) (Hom.ofIsogeny_ne_zero φ)

#print axioms general_twist_finite_sha

end PrimeTwists
