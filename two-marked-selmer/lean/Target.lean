import Selmer
import Exhaust

/-!
# The statements to be proved

The labels are ordered integer quadruples, with third root −r−s. Both
the numerator and denominator use all nonsingular labels under the
displayed height, including nonminimal labels. The size function appears
as the cardinality of the group itself in the target. Its finiteness is
a separate conjunct, so the value used by Nat.card on an infinite type
cannot be used to remove labels.
-/
open Filter Topology Finset
open TwoMarked.Coverage
namespace TwoMarked

def ExactAverage : Prop :=
  (∀ x : Label, (model x).Δ ≠ 0 → Finite (Selmer.Sel₂ x)) ∧
  Tendsto (fun N => (∑ x ∈ below Set.univ N, (Nat.card (Selmer.Sel₂ x) : ℝ)) /
    (below Set.univ N).card) atTop (𝓝 12) ∧
  ∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
    Tendsto (fun N =>
      (∑ x ∈ below (Exhaust.cut U) N, (Nat.card (Selmer.Sel₂ x) : ℝ)) /
        (below (Exhaust.cut U) N).card) atTop (𝓝 12)

end TwoMarked
