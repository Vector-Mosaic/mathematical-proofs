import KDDet

/-!
# Open stabilizers of algebraic models
-/

namespace PrimeTwists.Descent

open Filter
open scoped Topology

/-- Fixing the five algebraic coefficients is an open condition. -/
theorem near_fix_curve (W : WeierstrassCurve Tate.K) :
    ∀ᶠ g : GQ in 𝓝 1, W.map g.toRingHom = W := by
  have fix (x : Tate.K) : ∀ᶠ g : GQ in 𝓝 1, g x = x :=
    (IsLocallyConstant.iff_eventually_eq _).mp
      ((Algebra.IsIntegral.isIntegral (R := ℚ) x).isLocallyConstant_apply) 1
  filter_upwards [fix W.a₁, fix W.a₂, fix W.a₃, fix W.a₄, fix W.a₆] with g h₁ h₂ h₃ h₄ h₆
  exact WeierstrassCurve.ext h₁ h₂ h₃ h₄ h₆

#print axioms near_fix_curve
end PrimeTwists.Descent
