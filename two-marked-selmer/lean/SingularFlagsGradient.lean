import SingularFlagsBasic

/-! The gradient of a quartic discriminant. The minors below force the
gradient to point along a pure fourth power on the smooth locus. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap

variable {K : Type} [CommRing K]


def grad (f : Q K) : Q K :=
  ⟨768*f.a^2*f.e^3 - 384*f.a*f.b*f.d*f.e^2 - 256*f.a*f.c^2*f.e^2
      + 288*f.a*f.c*f.d^2*f.e - 54*f.a*f.d^4 + 144*f.b^2*f.c*f.e^2
      - 6*f.b^2*f.d^2*f.e - 80*f.b*f.c^2*f.d*f.e + 18*f.b*f.c*f.d^3
      + 16*f.c^4*f.e - 4*f.c^3*f.d^2,
   -192*f.a^2*f.d*f.e^2 + 288*f.a*f.b*f.c*f.e^2 - 12*f.a*f.b*f.d^2*f.e
      - 80*f.a*f.c^2*f.d*f.e + 18*f.a*f.c*f.d^3 - 108*f.b^3*f.e^2
      + 54*f.b^2*f.c*f.d*f.e - 12*f.b^2*f.d^3 - 8*f.b*f.c^3*f.e
      + 2*f.b*f.c^2*f.d^2,
   -256*f.a^2*f.c*f.e^2 + 144*f.a^2*f.d^2*f.e + 144*f.a*f.b^2*f.e^2
      - 160*f.a*f.b*f.c*f.d*f.e + 18*f.a*f.b*f.d^3 + 64*f.a*f.c^3*f.e
      - 12*f.a*f.c^2*f.d^2 + 18*f.b^3*f.d*f.e - 12*f.b^2*f.c^2*f.e
      + 2*f.b^2*f.c*f.d^2,
   -192*f.a^2*f.b*f.e^2 + 288*f.a^2*f.c*f.d*f.e - 108*f.a^2*f.d^3
      - 12*f.a*f.b^2*f.d*f.e - 80*f.a*f.b*f.c^2*f.e + 54*f.a*f.b*f.c*f.d^2
      - 8*f.a*f.c^3*f.d + 18*f.b^3*f.c*f.e - 12*f.b^3*f.d^2
      + 2*f.b^2*f.c^2*f.d,
   768*f.a^3*f.e^2 - 384*f.a^2*f.b*f.d*f.e - 256*f.a^2*f.c^2*f.e
      + 144*f.a^2*f.c*f.d^2 + 288*f.a*f.b^2*f.c*f.e - 6*f.a*f.b^2*f.d^2
      - 80*f.a*f.b*f.c^2*f.d + 16*f.a*f.c^4 - 54*f.b^4*f.e
      + 18*f.b^3*f.c*f.d - 4*f.b^2*f.c^3⟩

open Polynomial in
set_option maxHeartbeats 1800000 in
theorem disc_jet (f : Q K[X]) :
    (disc f).derivative.eval 0 =
      let h := grad (f.map (evalRingHom 0))
      h.a * f.a.derivative.eval 0 + h.b * f.b.derivative.eval 0 + h.c * f.c.derivative.eval 0 +
        h.d * f.d.derivative.eval 0 + h.e * f.e.derivative.eval 0 := by
  simp [grad, Q.map, disc, derivative_mul, derivative_pow]
  ring

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.disc_jet
