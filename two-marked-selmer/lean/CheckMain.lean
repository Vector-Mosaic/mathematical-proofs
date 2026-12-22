import Mean
import ProofAudit

/-! # Independently spell out the target with all three conclusions -/

open Filter Topology Finset TwoMarked TwoMarked.Coverage

#audit_theorem TwoMarked.exact_average :
  (∀ x : Label, (model x).Δ ≠ 0 → Finite (Selmer.Sel₂ x)) ∧
  Tendsto (fun N => (∑ x ∈ below Set.univ N, (Nat.card (Selmer.Sel₂ x) : ℝ)) /
    (below Set.univ N).card) atTop (𝓝 12) ∧
  ∀ (m : ℕ) [NeZero m] (U : Finset (Quad m)), U.Nonempty →
    Tendsto (fun N =>
      (∑ x ∈ below (Exhaust.cut U) N, (Nat.card (Selmer.Sel₂ x) : ℝ)) /
      (below (Exhaust.cut U) N).card) atTop (𝓝 12)
