import PackingTransfer
import PackingLabels
import Repulsion
import ClassBound

/-! # Closing the point, class-group and label estimates

The integral-point theorem uses rank. Descent bounds that rank before the
cubic feedback argument supplies a bound in terms of the discriminant. -/

noncomputable section
namespace TwoMarked.ClassBound

theorem points_bound : PointsBound :=
  points_of_integral (fun hε => Repulsion.integral_points_bound hε)

theorem pointwise_bound : Pointwise := pointwise points_bound

#print axioms points_bound
#print axioms pointwise_bound

end TwoMarked.ClassBound

namespace TwoMarked.Packing
open Division ClassBound

/-- All labels in a single short-equation fibre, without excluding repeated
points. The input root in K must generate the cubic field. -/
theorem short_fibre {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (x : Label), x ∈ below Set.univ N →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
      (∃ z : K, z ^ 3 + (coeff x).1 * z + (coeff x).2 = 0 ∧
        Algebra.adjoin ℚ ({z}:Set K) = ⊤) →
      ((labels N x).card : ℝ) ≤ C * (Nat.nthRoot 12 N : ℝ)^ε * (h₂ K:ℝ)^(0.803 : ℝ) :=
  fibre_power points_bound hε

#print axioms short_fibre

end TwoMarked.Packing
