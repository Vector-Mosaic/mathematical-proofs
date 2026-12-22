import PowerDiscard
import PowerChoice
import MaskSelection

/-! # Paying for all discarded representatives once -/

noncomputable section
namespace TwoMarked.Power
open Filter Finset Moving Mask Exhaust
open scoped Classical

theorem choose {q m : ℕ} [Fact q.Prime] {u : Coverage.Quad m}
    (hq : 101 ≤ q) (hu : Witnessed u)
    (ht : ∀ N, ∀ x ∈ unitFamily u N, Frequency.residue q x ∈ Witness.splitGood q)
    {A : ℕ → Finset StrictPair}
    (ha : ∀ N, A N ⊆ allPairs hq (unitFamily u) N) :
    ∃ s : Selection A constant 0.00000001, Cheap s := by
  obtain ⟨s,hs⟩ := selection_kept hq hu ht ha (by norm_num : (0:ℝ) < 0.00000001) (by norm_num)
  refine ⟨s,?_⟩
  unfold Cheap
  rw [hs]
  apply (discard u (P := fun _ => 0) (fun N => reduced q N u)
    one_constant (by norm_num : (0:ℝ) < 0.00000001) (by norm_num)).mono
  filter_upwards with N
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (drop_bound hq ht ha N (τ := 0.00000001))) (by positivity)

end TwoMarked.Power

#print axioms TwoMarked.Power.choose
