import PowerSaving
import CorollaryReal

/-! # Power savings on witnessed families at integer and real cutoffs -/

noncomputable section
open Filter Finset
open scoped Classical
namespace TwoMarked.Power

/-- Singleton estimate on the integral height scale. -/
def WitnessSaving : Prop :=
  ∀ (m : ℕ) [NeZero m] (u : Coverage.Quad m), Exhaust.Witnessed u →
    ∀ b : ℝ, 0 < b → Saves (fun N => avg (Exhaust.unitFamily u N) (fun x =>
      if Corollary.Beyond ⌊Flags.size N ^ b⌋₊ x then Moving.weight x else 0))

/-- Weighted tail over any fixed nonempty finite union of witnessed residue classes.
Here the height bound is H¹² and the prime threshold is H^β. -/
def WeightedTail : Prop :=
  ∀ (m : ℕ) [NeZero m] (U : Finset (Coverage.Quad m)), U.Nonempty →
    (∀ u ∈ U, Exhaust.Witnessed u) →
    ∀ β : ℝ, 0 < β →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop,
        (∑ x ∈ Corollary.labels (Exhaust.cut U) H,
          if ∃ p : ℕ, p.Prime ∧ H^β < p ∧ p^2 ∣ (model x).Δ.natAbs
          then 16 + (Nat.card (Selmer.Sel₂ x) : ℝ) else 0) /
          (Corollary.labels (Exhaust.cut U) H).card ≤ C * H^(-c)

end TwoMarked.Power
