module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# From products of joint traces to single traces

This is the two-dimensional identity in §6. All coefficients stay in the
original commutative ring, including in residue characteristic two.
-/

namespace PrimeTwists

/-- A right inverse suffices to express the adjugate as a scalar multiple. -/
theorem matrix_add_det_smul_rightInverse {R : Type*} [CommRing R]
    (Y Z : Matrix (Fin 2) (Fin 2) R) (hYZ : Y * Z = 1) :
    Y + Y.det • Z = Y.trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hadj : Y.adjugate = Y.det • Z := by
    calc
      Y.adjugate = Y.adjugate * (Y * Z) := by rw [hYZ, mul_one]
      _ = (Y.adjugate * Y) * Z := (mul_assoc _ _ _).symm
      _ = Y.det • Z := by rw [Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  rw [← hadj, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Left multiplication by an arbitrary matrix keeps the order of the factors. -/
theorem matrix_trace_mul {R : Type*} [CommRing R]
    (X Y Z : Matrix (Fin 2) (Fin 2) R) (hYZ : Y * Z = 1) :
    X.trace * Y.trace = (X * Y).trace + Y.det * (X * Z).trace := by
  calc
    X.trace * Y.trace = (X * (Y.trace • (1 : Matrix (Fin 2) (Fin 2) R))).trace := by
      rw [mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]
    _ = _ := by
      rw [← matrix_add_det_smul_rightInverse Y Z hYZ, mul_add, mul_smul_comm,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- A common determinant gives one scalar for the whole tuple of traces.
The group elements need not commute and the index type can be arbitrary. -/
theorem trace_mul {R G ι : Type*} [CommRing R] [Group G]
    (ρ : ι → G →* Matrix (Fin 2) (Fin 2) R) (δ : G → R)
    (hd : ∀ i g, (ρ i g).det = δ g) (g h : G) :
    (fun i => (ρ i g).trace) * (fun i => (ρ i h).trace) =
      (fun i => (ρ i (g * h)).trace) + δ h • (fun i => (ρ i (g * h⁻¹)).trace) := by
  funext i
  change (ρ i g).trace * (ρ i h).trace =
    (ρ i (g * h)).trace + δ h * (ρ i (g * h⁻¹)).trace
  rw [map_mul, map_mul, ← hd i h]
  exact matrix_trace_mul _ _ _ (by rw [← map_mul, mul_inv_cancel, map_one])

#print axioms matrix_add_det_smul_rightInverse
#print axioms matrix_trace_mul
#print axioms trace_mul

end PrimeTwists
