import QuarticTensorDisc
import QuarticGap

/-!
# Discriminant control of the four projective elementary-divisor gaps

An entry of maximal norm in a slot gives its projective gap. We state
the estimate for every entry, avoiding any choices of pivots.
-/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit

variable {p : ℕ} [Fact p.Prime]

theorem tensor_gap {B : Mat ℚ_[p]} {a b r s : ℚ_[p]} (h : label B = (a,b,r,s))
    (hint : LocalLift.integral B) (g : G' ℚ_[p]) (hout : LocalLift.integral (g • B))
    (i : Fin 4) (j k : Fin 2) :
    ‖256 * (weier a b r s).Δ‖ * ‖g.val i j k‖^4 ≤ ‖(g.val i).det‖^2 := by
  rw [← disc_quarticOf h i]
  exact gap (g.isUnit_det i).ne_zero (integral_quarticOf hint i) (integral_quarticOf hout i)
    (transforms_quarticOf g.val B g.property i) j k

end TwoMarked.QuarticGap

#print axioms TwoMarked.QuarticGap.tensor_gap

