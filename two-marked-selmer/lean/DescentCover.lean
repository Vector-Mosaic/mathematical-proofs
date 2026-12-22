import DescentCorrespondence
import OrbitSoluble

/-! The geometric input to solubility holds over every field
of characteristic zero. -/
noncomputable section
namespace TwoMarked.Selmer.Descent
variable {x : Label}

theorem coverCriterion (hd : (model x).Δ ≠ 0) : CoverCriterion x := by
  intro F _ _ B g
  exact soluble_iff_transport F hd

end TwoMarked.Selmer.Descent
#print axioms TwoMarked.Selmer.Descent.coverCriterion
