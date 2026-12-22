import Jacobian
import JacobianAction

/-!
# Lie transport and the transverse determinant

The same Jacobian works at every geometric translate of B₀. This statement
uses only matrix algebra. Chart-level applications also allow any change of
section whose label derivatives agree.
-/
open Matrix
noncomputable section
namespace TwoMarked.Jacobian
open Orbit
variable {K : Type} [Field K]

/-- Identity on the coordinates of the labels, conjugation in the four slots. -/
def ad4 (g : Fin 4 → Orbit.Small K) : Matrix Col Col K :=
  fromBlocks (blockDiagonal (fun i => adj (g i))) 0 0 1

theorem det_ad4 {g : Fin 4 → Orbit.Small K} (h : ∀ i, (g i).det ≠ 0) : (ad4 g).det = 1 := by
  rw [ad4,det_fromBlocks_zero₁₂,det_blockDiagonal,det_one]
  simp [fun i => det_adj (h i)]

theorem ne_dets {g : Fin 4 → Orbit.Small K} (h : factor g ≠ 0) :
    ∀ i, (g i).det ≠ 0 := by
  simp only [factor,ne_eq,mul_eq_zero,not_or] at h
  intro i
  fin_cases i
  · exact h.1.1
  · exact h.1.2
  · exact h.2.1
  · exact h.2.2

theorem raw_transport {g : Fin 4 → Orbit.Small K} (h : factor g ≠ 0)
    (B : Mat K) (W : Fin 4 → Mat K) :
    raw (transform g B) (transform g ∘ W) * ad4 g = rho g * raw B W := by
  ext x j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sum_type]
  have e := rho_entry g (direction B W j) x
  change _ = (∑ t : Idx, rho g x t * direction B W j t.1 t.2)
  rw [e]
  rcases j with ⟨j,i⟩ | j
  · have a := congrArg (fun M : Mat K => M x.1 x.2) (adj_slot g B i (ne_dets h i) j)
    simp only [Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul] at a
    simp [ad4,raw,direction,Fintype.sum_prod_type,blockDiagonal_apply, mul_ite]
    simpa only [mul_comm] using a
  · simp [ad4,raw,direction,Matrix.one_apply]

theorem jac_transport {g : Fin 4 → Orbit.Small K} (h : factor g ≠ 0)
    (B : Mat K) (W : Fin 4 → Mat K) :
    (jac (transform g B) (transform g ∘ W)).det = factor g ^ 8 * (jac B W).det := by
  have e := congrArg (fun M : Matrix Idx Col K => (M.submatrix row col).det)
    (raw_transport h B W)
  rw [← submatrix_mul_equiv _ _ _ col, ← submatrix_mul_equiv _ _ _ row col,
    det_mul,det_mul,det_submatrix_equiv_self,det_submatrix_equiv_self,
    det_ad4 (ne_dets h),det_rho,mul_one] at e
  exact e

theorem geometric_transport {g : Fin 4 → Orbit.Small K} (h : factor g = 1)
    (a b r s : K) :
    (jac (transform g (B0 a b r s)) (transform g ∘ base)).det = 48 := by
  rw [jac_transport (h.trans_ne one_ne_zero),h,one_pow,one_mul,det_B0]

end TwoMarked.Jacobian
#print axioms TwoMarked.Jacobian.geometric_transport
