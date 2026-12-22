import IncidenceBorderTri
import IncidenceGeometricShift

/-! Changing complementary vectors acts by a unimodular congruence
even when the complementary pair matrix is singular. -/

noncomputable section
namespace TwoMarked.Incidence.Geometric
open Matrix
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
variable {B : Fin 16 → R} {v : Frame K}

theorem Singular.L_shift (h : Singular B v) (w : Frame K) (s : Fin 4 → K) :
    L B v (shift v w s) = L B v w := by
  rw [L, Border.congruence B v w s (h.M_shift w s) (h.n_shift w s) (h.t_shift w s),
    det_mul, det_mul, det_transpose, Border.tri_det, one_mul, mul_one]
  rfl

end TwoMarked.Incidence.Geometric

#print axioms TwoMarked.Incidence.Geometric.Singular.L_shift
