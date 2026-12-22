import SingularFlagsBasic

/-! Coefficient identities on the centered chart. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap

variable {K : Type} [CommRing K]


theorem centered_ab {B : Mat K} (h : Centered B) :
    (firstQuartic B).a = 0 ∧ (firstQuartic B).b = 0 := by
  rcases h with ⟨h0,h1,h2,h3,h4⟩
  simp [firstQuartic, discrQuad, qmid, leftQuad, quad, slice, unrow,
    vecMul, dotProduct, Fin.sum_univ_four, QuarticGap.row, coord, Matrix.det_fin_two,
    h0,h1,h2,h3,h4]

open Polynomial

set_option maxHeartbeats 500000 in
theorem disc_derivative {f : Q K[X]} (ha : f.a.eval 0 = 0) (hb : f.b.eval 0 = 0) :
    (disc f).derivative.eval 0 =
      -4 * (f.a.derivative.eval 0) * (f.c.eval 0)^3 *
        ((f.d.eval 0)^2 - 4*f.c.eval 0*f.e.eval 0) := by
  simp [disc, derivative_mul, derivative_pow, ha, hb]
  ring

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.centered_ab
#print axioms TwoMarked.SingularFlags.disc_derivative
