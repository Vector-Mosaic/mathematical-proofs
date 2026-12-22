import IncidenceBorderMatrix
import IncidenceGeometricMap

/-! Passing the singularity through the integral model keeps a nonzero
integer determinant before any orthogonalization. -/

noncomputable section
namespace TwoMarked.Incidence.Border

open Geometric Flags Transference

variable {B : Vec 16} {v w : Inputs}

theorem singular_real (hs : Singular B (fun i j => (v i j : ℚ))) :
    Singular B (real v) := by
  have hu := (singular_map_iff (Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) B v).mp hs
  exact (singular_map_iff (Int.castRingHom ℝ) (Int.cast_injective (α := ℝ)) B v).mpr hu

theorem integer_nonzero (hL : Geometric.L B (fun i j => (v i j : ℚ)) (fun i j => (w i j : ℚ)) ≠ 0) :
    Geometric.L B v w ≠ 0 := by
  intro he
  apply hL
  exact (map_L (Int.castRingHom ℚ) B v w).symm.trans (by rw [he,map_zero])

theorem real_det (B : Vec 16) (v w : Inputs) :
    Geometric.L B (real v) (real w) = ((Geometric.L B v w : ℤ) : ℝ) :=
  (map_L (Int.castRingHom ℝ) B v w).symm

theorem perp_shift (hw : ∀ i, Flags.wedge (v i) (w i) = 1) :
    perp v = shift (real v) (real w) (shear v w) := by
  funext i j
  exact perp_eq hw i j

end TwoMarked.Incidence.Border

#print axioms TwoMarked.Incidence.Border.integer_nonzero
