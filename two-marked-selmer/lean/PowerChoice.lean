import PowerSaving
import Selection

/-! # A choice of representatives with a quantitative exceptional set -/

noncomputable section
namespace TwoMarked.Power
open Moving
open scoped Classical

def Cheap {A : ℕ → Finset StrictPair} {C τ : ℝ} (s : Selection A C τ) :=
  Saves (fun N => (((A N \ s.kept N).card:ℝ) / (Nat.nthRoot 12 N:ℝ)^8))

end TwoMarked.Power
