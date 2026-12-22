import Mask
import TransferenceCusp

/-! At the global dilation, a smooth discriminant zero excludes an
additive reduction of the underlying two-marked equation. -/

namespace TwoMarked.Mask
open Orbit Glue

theorem nodal_cubic (p : ℕ) [Fact p.Prime] (hp : 17 ≤ p) (A : Mat ℤ) {x : Label}
    (h : Orbit.label (rationalize A) = Projection.scaled 4 x)
    (hs : SingularFlags.Smooth ((Int.castRingHom (ZMod p)).mapMatrix A)) :
    ¬ p ∣ (model x).c₄.natAbs := by
  have h' : Orbit.label (rationalize A) =
      Orbit.dilate ((4 : ℤ) : ℚ) ((x.1:ℚ),x.2.1,x.2.2.1,x.2.2.2) := by
    simpa [Projection.scaled] using h
  exact SingularFlags.nodal_c4 (M := 4) (by omega) h' hs

end TwoMarked.Mask

#print axioms TwoMarked.Mask.nodal_cubic
