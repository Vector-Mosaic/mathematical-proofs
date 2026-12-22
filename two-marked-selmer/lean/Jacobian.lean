import JacobianBase

/-!
# Constant Jacobian, calculated on the zero section

Order coefficients by weight −2i₁ + i₂ + i₃ + i₄.  The derivative in this
order is block upper triangular; the four diagonal blocks have determinants
3, 1, 8 and 2 over any commutative ring.
-/
open Matrix
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

variable {K : Type} [CommRing K]

def diagonal (a : K) : Fin 4 → Mat K :=
  ![!![1,a,0,0; 0,1,-1,0; 0,1,0,-1; 0,1,1,1],
    !![1,1,1,1; 0,1,0,0; 0,0,1,0; 0,0,0,1],
    !![1,1,1,1; -1,1,-1,-1; -1,-1,1,-1; -1,-1,-1,1],
    !![0,1,1,0; 1,0,1,0; 1,1,0,0; 0,0,0,1]]

theorem diagonal_product (a : K) : (∏ i : Fin 4, (diagonal a i).det) = 48 := by
  rw [Fin.prod_univ_four]
  rw [det_succ_row_zero,det_succ_row_zero (diagonal a 1),det_succ_row_zero (diagonal a 2),
    det_succ_row_zero (diagonal a 3)]
  simp [Fin.sum_univ_four, det_fin_three,diagonal, Fin.succAbove, Fin.ext_iff]
  ring

set_option maxHeartbeats 2000000 in
theorem block_diag (a b r s : K) (i : Fin 4) :
    (jac (B0 a b r s) base).submatrix (Prod.mk i) (Prod.mk i) = diagonal a i := by
  ext x y
  fin_cases i <;> fin_cases x <;> fin_cases y <;>
    simp [submatrix_apply, jac, raw, direction, base, row, col, slot, gen, B0, diagonal,
      Matrix.mul_apply, Fin.sum_univ_four, pair, hi, lo, Matrix.one_apply, Function.swap, vecHead, vecTail]

set_option maxHeartbeats 4000000 in
theorem triangular (a b r s : K) :
    (jac (B0 a b r s) base).BlockTriangular Prod.fst := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change j < i at h
  fin_cases i <;> fin_cases j <;> try exact False.elim ((by decide : ¬ _) h)
  all_goals
    fin_cases x <;> fin_cases y <;>
      simp [jac, raw, direction, base, row, col, slot, gen, B0, Matrix.mul_apply,
        Fin.sum_univ_four, pair, hi, lo, Matrix.one_apply, Function.swap, vecHead, vecTail]

theorem det_B0 (a b r s : K) : (jac (B0 a b r s) base).det = 48 := by
  rw [det_blocks _ (triangular a b r s)]
  simp_rw [block_diag]
  exact diagonal_product a

end TwoMarked.Jacobian
#print axioms TwoMarked.Jacobian.det_B0
