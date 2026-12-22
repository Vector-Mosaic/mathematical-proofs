import ProjectionLimit
import BidegreeCount

/-! # The intermediate range on the balanced locus -/

noncomputable section
namespace TwoMarked.Projection
open Filter Topology Finset Orbit Exhaust Moving

/-- The asymptotic count of the actual projected label-class pairs.
Only the construction of bounded balanced representatives precedes it. -/
theorem middle_limit {m : ℕ} {u : Coverage.Quad m} (hu : Witnessed u)
    (E : ℕ → Finset StrictPair) (B : ℕ → StrictPair → Mat ℤ)
    {M : ℚ} (hM : M ≠ 0) {C τ : ℝ}
    (hτ : 0 ≤ τ) (hc : 72*τ ≤ 0.001)
    (hE : ∀ᶠ N in atTop, ∀ a ∈ E N, Admissible u N M C τ a (B N a))
    (hB : ∀ᶠ N in atTop, InjectiveOn (E N) (B N)) :
    Tendsto (fun N : ℕ => ((E N).card:ℝ)/(Nat.nthRoot 12 N:ℝ)^8) atTop (𝓝 0) :=
  middle_limit_of_dual (D := Bidegree.dualConstant) (@Bidegree.dual_estimate)
    hu E B hM hτ hc hE hB

end TwoMarked.Projection
#print axioms TwoMarked.Projection.middle_limit

