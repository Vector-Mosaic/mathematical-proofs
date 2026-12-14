import MPWeights

/-! The number of square roots among units is bounded independently of the argument. -/

noncomputable section

namespace PrimeTwists.Moment

theorem weight_bound (M : ℕ) [NeZero M] (d : ℕ) :
    ‖weight M d‖ ≤ (Fintype.card (ZMod M)ˣ : ℝ) := by
  unfold weight
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ : (ZMod M)ˣ, (1 : ℝ))
  · exact Finset.sum_le_sum fun _ _ => by split <;> simp
  · simp

#print axioms weight_bound

end PrimeTwists.Moment
