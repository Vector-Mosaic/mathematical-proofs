import GlueCoset

/-! # The simultaneous diagonal move

For a nonzero scalar t use diag(1,t) in each slot and absorb t⁻²
into the first slot. The determinant product is one. -/

noncomputable section
namespace TwoMarked.NodalLift

open Orbit Glue Matrix

def diag {R : Type} [CommRing R] (t : R) : Orbit.Small R := !![1,0;0,t]

variable {F : Type} [Field F]

def move (t : F) (ht : t ≠ 0) : G' F :=
  ⟨![(t^2)⁻¹ • diag t, diag t, diag t, diag t], by
    simp [factor, diag, Matrix.det_fin_two]
    field_simp⟩

theorem move_val (t : F) (ht : t ≠ 0) :
    (move t ht).val = ![(t^2)⁻¹ • diag t, diag t, diag t, diag t] := rfl

theorem pair_diag (s t : F) :
    pair (s • diag t) (diag t) = s • Matrix.diagonal ![1, t, t, t^2] := by
  ext i j
  rw [Matrix.smul_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [pair, hi, lo, diag]
  ring

theorem diag_pair (t : F) :
    pair (diag t) (diag t) = Matrix.diagonal ![1, t, t, t^2] := by
  simpa using pair_diag 1 t

/-- The exponent added to an entry is its number of second indices minus two. -/
theorem move_action (t : F) (ht : t ≠ 0) (B : Mat F) :
    move t ht • B = !![
      (t^2)⁻¹ * B 0 0, t⁻¹ * B 0 1, t⁻¹ * B 0 2, B 0 3;
      t⁻¹ * B 1 0, B 1 1, B 1 2, t * B 1 3;
      t⁻¹ * B 2 0, B 2 1, B 2 2, t * B 2 3;
      B 3 0, t * B 3 1, t * B 3 2, t^2 * B 3 3] := by
  rw [G'.smul_def, move_val, transform]
  change (pair ((t^2)⁻¹ • diag t) (diag t) * B * (pair (diag t) (diag t))ᵀ) = _
  rw [pair_diag, diag_pair, Matrix.diagonal_transpose, Matrix.smul_mul, Matrix.smul_mul]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 600000 in
theorem move_integral {B : Mat ℚ_[p]} (hint : LocalLift.integral B)
    (hz : B 2 0 = 0 ∧ B 1 0 = 0 ∧ B 0 2 = 0 ∧ B 0 1 = 0)
    {t : ℚ_[p]} (ht : t ≠ 0) (ht' : ‖t‖ ≤ 1) (hd : ‖B 0 0‖ ≤ ‖t‖^2) :
    LocalLift.integral (move t ht • B) := by
  have h₀ : ‖(t^2)⁻¹ * B 0 0‖ ≤ 1 := by
    rw [norm_mul, norm_inv, norm_pow]
    exact inv_mul_le_one_of_le₀ hd (sq_nonneg _)
  have h₁ (i j) := LocalLift.mul_le ht' (hint i j)
  have h₂ (i j) := LocalLift.mul_le (show ‖t^2‖ ≤ 1 by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht') (hint i j)
  have hI : ∀ i j, ‖B i j‖ ≤ 1 := hint
  rw [move_action]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, hI, h₀, h₁, h₂, -norm_mul, -norm_inv, -norm_pow]

theorem move_mem {B : Mat ℚ_[p]} (hint : LocalLift.integral B)
    (hz : B 2 0 = 0 ∧ B 1 0 = 0 ∧ B 0 2 = 0 ∧ B 0 1 = 0)
    {t : ℚ_[p]} (ht : t ≠ 0) (ht' : ‖t‖ ≤ 1) (hd : ‖B 0 0‖ ≤ ‖t‖^2) :
    localClass (project (move t ht)) ∈ choices B := by
  rw [mem_choices, project_smul]
  exact move_integral hint hz ht ht' hd

end TwoMarked.NodalLift
