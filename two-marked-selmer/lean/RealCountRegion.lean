import ComparisonLabelCell
import RealCountPacket
import LocalLiftRealSoluble

/-! # Normalized real labels and the tensor window -/
open MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace TwoMarked.RealCount
open Orbit QuarticGap LocalLift Comparison.Tensor

abbrev GridPoint := (Fin 4 × Fin 4) → ℝ

def unflatten (z : GridPoint) : Mat ℝ := Matrix.of fun i j => z (i,j)

lemma continuous_unflatten : Continuous unflatten := by
  unfold unflatten
  fun_prop

lemma norm_unflatten (z : GridPoint) : ‖unflatten z‖ = ‖z‖ := by
  apply le_antisymm
  · apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
    exact fun i j => norm_le_pi_norm z (i,j)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun i => (Matrix.norm_le_iff (norm_nonneg _) (A := unflatten z)).mp le_rfl i.1 i.2

def unitLabels : Set (Fin 4 → ℝ) :=
  {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 ∧ |x 3| ≤ 1 ∧ |x 2 + x 3| ≤ 1}

def unitTensors : Set (Mat ℝ) :=
  {B | readLabel B ∈ unitLabels ∧ disc (firstQuartic B) ≠ 0 ∧ Soluble B}

def gridWeight (n : ℕ) (z : GridPoint) : ℝ :=
  8 * weight (G' ℤ) (cutoff unitTensors n) (unflatten z)

lemma gridWeight_nonneg (n : ℕ) (z : GridPoint) : 0 ≤ gridWeight n z :=
  mul_nonneg (by norm_num) (weight_nonneg _ _ _)

lemma gridWeight_bound (n : ℕ) (z : GridPoint) : ‖gridWeight n z‖ ≤ 8 := by
  rw [gridWeight,norm_mul]
  simpa using mul_le_mul_of_nonneg_left
    (weight_le (G' ℤ) (cutoff unitTensors n) (unflatten z)) (show (0 : ℝ) ≤ 8 by norm_num)

lemma gridWeight_vanish (n : ℕ) (z : GridPoint) (hz : (n : ℝ) < ‖z‖) : gridWeight n z = 0 := by
  have h : unflatten z ∉ cutoff unitTensors n := by
    intro hm
    exact hz.not_ge ((norm_unflatten z).symm.le.trans hm.2)
  rw [gridWeight, weight_vanish _ h, mul_zero]

lemma closed_unitLabels : IsClosed unitLabels := by
  simp only [unitLabels,Set.ofPred_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_le _ continuous_const; fun_prop

end TwoMarked.RealCount

