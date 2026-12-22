import JacobianBase
import OrbitCompose

/-!
# Equivariance of orbit tangents

Over any field, the determinant of the conjugation action on traceless
two by two matrices is 1. The determinant on the coefficient space is
the eighth power of the product of determinants of the four factors.
-/
open Matrix
noncomputable section
namespace TwoMarked.Jacobian
open Orbit
variable {K : Type} [Field K]

/-- Conjugation in the chosen basis, before dividing by the determinant. -/
def preAdj (g : Orbit.Small K) : Matrix (Fin 3) (Fin 3) K :=
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  !![a*d+b*c,-a*c,b*d; -2*a*b,a^2,-b^2; 2*c*d,-c^2,d^2]

def adj (g : Orbit.Small K) := (g.det)⁻¹ • preAdj g

theorem det_adj {g : Orbit.Small K} (h : g.det ≠ 0) : (adj g).det = 1 := by
  have e : (preAdj g).det = g.det ^ 3 := by
    simp [preAdj,det_fin_three,det_fin_two]
    ring
  rw [adj,Matrix.det_smul,e,Fintype.card_fin,← mul_pow,inv_mul_cancel₀ h,one_pow]

set_option maxHeartbeats 1000000 in
theorem adj_lie {g : Orbit.Small K} (h : g.det ≠ 0) (j : Fin 3) :
    (∑ i, adj g i j • gen i) * g = g * gen j := by
  have e : (∑ i, preAdj g i j • gen i) * g = g.det • (g * gen j) := by
    ext r s
    fin_cases j <;> fin_cases r <;> fin_cases s <;>
      simp [preAdj,gen,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_three] <;>
      ring
  simp only [adj,Matrix.smul_apply,smul_eq_mul, mul_smul, ← Finset.smul_sum,
    Matrix.smul_mul]
  rw [e,smul_smul,inv_mul_cancel₀ h,one_smul]

def active (i : Fin 4) (X : Orbit.Small K) : Fin 4 → Orbit.Small K :=
  fun j => if j = i then X else 1

theorem slot_action (B : Mat K) (i : Fin 4) (X : Orbit.Small K) :
    slot B i X = transform (active i X) B := by
  fin_cases i <;> simp [slot, active, transform]

theorem active_mul {g : Fin 4 → Orbit.Small K} {i : Fin 4} {X Y : Orbit.Small K}
    (h : X * g i = g i * Y) : active i X * g = g * active i Y := by
  ext j : 1
  by_cases hj : j = i
  · subst j
    simp [active,h]
  · simp [active,hj]

def slotMap (B : Mat K) (i : Fin 4) : Orbit.Small K →ₗ[K] Mat K where
  toFun := slot B i
  map_add' := by
    intro A C
    have l : pair (A+C) (1 : Orbit.Small K) = pair A 1 + pair C 1 := by
      ext r s
      simp only [pair,of_apply,Matrix.add_apply,add_mul]
    have r : pair (1 : Orbit.Small K) (A+C) = pair 1 A + pair 1 C := by
      ext r s
      simp only [pair,of_apply,Matrix.add_apply,mul_add]
    fin_cases i <;> simp [slot,l,r,Matrix.add_mul,Matrix.mul_add]
  map_smul' := by
    intro c A
    have l : pair (c • A) (1 : Orbit.Small K) = c • pair A 1 := by
      ext r s
      simp only [pair,of_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
    have r : pair (1 : Orbit.Small K) (c • A) = c • pair 1 A := by
      ext r s
      simp only [pair,of_apply,Matrix.smul_apply,smul_eq_mul,mul_left_comm]
    fin_cases i <;> simp [slot,l,r]

theorem adj_slot (g : Fin 4 → Orbit.Small K) (B : Mat K) (i : Fin 4)
    (h : (g i).det ≠ 0) (j : Fin 3) :
    ∑ t, adj (g i) t j • slot (transform g B) i (gen t) =
      transform g (slot B i (gen j)) := by
  have e := active_mul (g := g) (i := i) (adj_lie h j)
  calc
    _ = slotMap (transform g B) i (∑ t, adj (g i) t j • gen t) := by
      rw [map_sum]
      simp only [map_smul]
      rfl
    _ = _ := by
      change slot _ _ _ = _
      rw [slot_action, ← transform_mul,e,transform_mul,← slot_action]

/-- The matrix of the action on coefficient vectors. -/
def rho (g : Fin 4 → Orbit.Small K) : Matrix Idx Idx K :=
  Matrix.kroneckerMap (· * ·) (pair (g 0) (g 1)) (pair (g 2) (g 3))

theorem det_rho (g : Fin 4 → Orbit.Small K) : (rho g).det = factor g ^ 8 := by
  simp only [rho,det_kronecker,det_pair,Fintype.card_fin,factor]
  ring

theorem rho_entry (g : Fin 4 → Orbit.Small K) (B : Mat K) (i : Idx) :
    ∑ j : Idx, rho g i j * B j.1 j.2 = transform g B i.1 i.2 := by
  simp only [rho,kroneckerMap_apply,Fintype.sum_prod_type,transform,Matrix.mul_apply,
    Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro y _
  refine Finset.sum_congr rfl ?_
  intro x _
  ring

end TwoMarked.Jacobian
