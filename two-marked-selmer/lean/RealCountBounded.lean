import RealCountShear

/-! # Real representatives in a box -/
noncomputable section
namespace TwoMarked.RealCount
open Orbit

def HasBoundedRep (B : Mat ℤ) (R : ℝ) : Prop :=
  ∃ g : G ℝ, ∀ i j, |(g • realMat B) i j| ≤ R

end TwoMarked.RealCount
