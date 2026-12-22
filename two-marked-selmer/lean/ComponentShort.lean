import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-! The short Weierstrass equation used in the integral-point bounds. -/

namespace TwoMarked.Component

/-- The equation y² = x³ + Ax + B with its specified coefficients. -/
def short {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R :=
  ⟨0,0,0,A,B⟩

end TwoMarked.Component
