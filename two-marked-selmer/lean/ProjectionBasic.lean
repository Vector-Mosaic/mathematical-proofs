import QuarticTensorSlice
import OrbitFiber

/-!
# The determinant projection as a restriction of a quadratic form

Flatten on the two retained slots. For S = B J Bᵀ, the projection is
one half the restriction of S to rank-one rows. Comparing coefficients
shows that the only ambiguity in S is a multiple of J itself.
-/

noncomputable section
namespace TwoMarked.Projection
open Orbit
open Matrix hiding J gram

variable {K L : Type} [CommRing K] [CommRing L]

/-- Swap slots two and three. -/
def middle (B : Mat K) : Mat K := Matrix.of fun i j =>
  B (coord (hi i,hi j)) (coord (lo i,lo j))

def flat (i : Fin 2) (B : Mat K) : Mat K := ![B,middle B] i

/-- Symmetric matrix of the determinant, polarized on the four rows. -/
def S (B : Mat K) : Mat K := B * J * Bᵀ

def rowDet (B : Mat K) (i : Fin 4) : K :=
  B i 0 * B i 3 - B i 1 * B i 2

/-- Coefficients fᵢⱼ in the chart (1,x), (1,y). -/
def front (B : Mat K) : (Fin 3 × Fin 3) → K := fun ij =>
  ![![rowDet B 0,S B 0 1,rowDet B 1],
    ![S B 0 2,S B 0 3 + S B 1 2,S B 1 3],
    ![rowDet B 2,S B 2 3,rowDet B 3]] ij.1 ij.2

def form (i : Fin 2) (B : Mat K) := front (flat i B)

omit [CommRing K] in
theorem flat_involutive (i : Fin 2) (B : Mat K) : flat i (flat i B) = B := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem map_flat (φ : K →+* L) (i : Fin 2) (B : Mat K) :
    φ.mapMatrix (flat i B) = flat i (φ.mapMatrix B) := by fin_cases i <;> rfl

theorem S_apply (B : Mat K) (i j : Fin 4) :
    S B i j = B i 0 * B j 3 - B i 1 * B j 2 - B i 2 * B j 1 + B i 3 * B j 0 := by
  simp [S, Matrix.mul_apply, Fin.sum_univ_four, J]
  ring

theorem S_comm (B : Mat K) (i j : Fin 4) : S B i j = S B j i := by
  rw [S_apply, S_apply]
  ring

theorem S_diag (B : Mat K) (i : Fin 4) : S B i i = 2 * rowDet B i := by
  rw [S_apply, rowDet]
  ring

theorem map_form (φ : K →+* L) (i : Fin 2) (B : Mat K) (c : Fin 3 × Fin 3) :
    φ (form i B c) = form i (φ.mapMatrix B) c := by
  obtain ⟨j,k⟩ := c
  rw [form, form, ← map_flat]
  fin_cases j <;> fin_cases k <;> simp [front, rowDet, S_apply]

theorem front_eval (B : Mat K) (x y : K) :
    ∑ ij : Fin 3 × Fin 3, front B ij * (![1,x,x^2] ij.1 * ![1,y,y^2] ij.2) =
      (QuarticGap.slice B 1 x 1 y).det := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, front, rowDet, S_apply,
    QuarticGap.slice, QuarticGap.unrow, QuarticGap.row, coord, Matrix.det_fin_two,
    Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  ring

theorem front_eq_S {B D : Mat K} (h : front B = front D) :
    ∃ t : K, S B - S D = t • J := by
  have h00 : rowDet B 0 = rowDet D 0 := congrFun h (0,0)
  have h11 : rowDet B 1 = rowDet D 1 := congrFun h (0,2)
  have h22 : rowDet B 2 = rowDet D 2 := congrFun h (2,0)
  have h33 : rowDet B 3 = rowDet D 3 := congrFun h (2,2)
  have h01 : S B 0 1 = S D 0 1 := congrFun h (0,1)
  have h02 : S B 0 2 = S D 0 2 := congrFun h (1,0)
  have h13 : S B 1 3 = S D 1 3 := congrFun h (1,2)
  have h23 : S B 2 3 = S D 2 3 := congrFun h (2,1)
  have hm : S B 0 3 + S B 1 2 = S D 0 3 + S D 1 2 := congrFun h (1,1)
  refine ⟨S B 0 3 - S D 0 3, ?_⟩
  have hc (A : Mat K) (i j : Fin 4) : S A i j = S A j i := S_comm A i j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S_diag, J, h00, h11, h22, h33, h01, h02, h13, h23, hc _ 1 0, hc _ 2 0, hc _ 2 1,
      hc _ 3 0, hc _ 3 1, hc _ 3 2] <;> linear_combination hm

theorem gram_front_shift {B D : Mat K} (h : front B = front D) :
    ∃ t : K, gram Bᵀ - gram Dᵀ = t • (1 : Mat K) := by
  obtain ⟨t,ht⟩ := front_eq_S h
  refine ⟨t,?_⟩
  have e (A : Mat K) : gram Aᵀ = J * S A := by simp [gram,S,Matrix.mul_assoc]
  rw [e, e, ← Matrix.mul_sub, ht, Matrix.mul_smul, J_sq]

theorem gram_front_charpoly (B : Mat K) :
    (gram Bᵀ).charpoly = (gram B).charpoly := by
  rw [gram, transpose_transpose, gram, Matrix.mul_assoc _ J, Matrix.mul_assoc _ J]
  exact Matrix.charpoly_mul_comm _ _

end TwoMarked.Projection

