import JacobianTransport

/-!
# Transverse derivative

A differential of the invariant map kills all orbit directions. For any
four remaining columns, even dependent ones, the full determinant is 48
times the determinant of their image. This is the linear algebra behind
using any local section, independent of the field of the matching element.
-/

open Matrix
noncomputable section
namespace TwoMarked.Jacobian
open Orbit
variable {K : Type} [Field K]

theorem det_complement {A : Matrix Col Lie K} {W : Matrix Col (Fin 4) K}
    (h : (fromCols A W).det ≠ 0)
    (P : Matrix (Fin 4) Col K) (ha : P * A = 0) (hw : P * W = 1)
    (G : Matrix Col (Fin 4) K) :
    (fromCols A G).det = (fromCols A W).det * (P * G).det := by
  let X := (fromCols A W)⁻¹ * G
  have e : fromCols A W * X = G := by
    rw [show X = _ from rfl,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
      Matrix.one_mul]
  have m : A * X.toRows₁ + W * X.toRows₂ = G := by
    rw [← Matrix.fromCols_mul_fromRows,fromRows_toRows,e]
  have hg : P * G = X.toRows₂ := by
    have := congrArg (P * ·) m
    simpa only [Matrix.mul_add, ← Matrix.mul_assoc,ha,hw,Matrix.zero_mul,Matrix.one_mul,zero_add]
      using this.symm
  have q : fromCols A G = fromCols A W * fromBlocks 1 X.toRows₁ 0 (P * G) := by
    rw [hg,fromCols_mul_fromBlocks,Matrix.mul_one,Matrix.mul_zero,add_zero,m]
  rw [q,det_mul,det_fromBlocks_zero₂₁,det_one,one_mul]

/-- Raw column matrix with its rows reindexing the tensor coefficients;
ordering by weight on both sides recovers the Jacobian. -/
def square (B : Mat K) (W : Fin 4 → Mat K) : Matrix Col Col K :=
  (raw B W).submatrix (row ∘ col.symm) id

def rows (W : Fin 4 → Mat K) : Matrix Col (Fin 4) K :=
  Matrix.of fun t j => W j (row (col.symm t)).1 (row (col.symm t)).2

def vertical (B : Mat K) : Matrix Col Lie K :=
  Matrix.of fun i j => slot B j.2 (gen j.1) (row (col.symm i)).1 (row (col.symm i)).2

theorem det_square (B : Mat K) (W : Fin 4 → Mat K) :
    (square B W).det = (jac B W).det := by
  rw [← Matrix.det_submatrix_equiv_self col (square B W)]
  congr 1
  ext i j
  simp [square, jac]

theorem split (B : Mat K) (W : Fin 4 → Mat K) :
    square B W = fromCols (vertical B) (rows W) := by
  ext i j
  cases j <;> rfl

theorem det_arbitrary [CharZero K] {g : Fin 4 → Orbit.Small K} (h : factor g = 1)
    (a b r s : K) (P : Matrix (Fin 4) Col K)
    (ha : P * vertical (transform g (B0 a b r s)) = 0)
    (hw : P * rows (transform g ∘ base) = 1) (W : Fin 4 → Mat K) :
    (jac (transform g (B0 a b r s)) W).det = 48 * (P * rows W).det := by
  have e := geometric_transport h a b r s
  rw [← det_square,split] at e ⊢
  exact (det_complement (e.trans_ne (by norm_num)) P ha hw (rows W)).trans
    (congrArg (· * _) e)

end TwoMarked.Jacobian
