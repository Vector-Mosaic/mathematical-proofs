import UpperFieldShort
import FieldSelmerWeight
import ClassBoundGenerator
import Moving

/-! # The pointwise Selmer weight in terms of the short division field -/

noncomputable section
open scoped Classical NumberField
open NumberField Module
namespace TwoMarked.UpperBound

theorem short_weight :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (x : Label), x ∈ below Set.univ N →
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
        (∃ z : K, z ^ 3 + (Division.coeff x).1 * z + (Division.coeff x).2 = 0 ∧
          Algebra.adjoin ℚ ({z} : Set K) = ⊤) →
        Moving.weight x ≤ C * (Nat.nthRoot 12 N : ℝ)^(1/100:ℝ) * (ClassBound.h₂ K:ℝ) := by
  obtain ⟨C,hC,h⟩ := FieldSelmer.label_weight (show 0 < (1/100 : ℝ)/12 by norm_num)
  refine ⟨max 1 (C * 2^(1/100 : ℝ)), le_max_left _ _, ?_⟩
  intro N x hx K instF instN hd
  rintro ⟨z,hz,hgen⟩
  have hn := short_irreducible K hd hz hgen
  apply (h N x hx hn K hd _ (unshift K hz)).trans
  change C * (N : ℝ)^((1/100 : ℝ)/12) * (ClassBound.h₂ K : ℝ) ≤ _
  have hb := cutoff_power (show 0 < (1/100 : ℝ) by norm_num) N
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left hb hC.le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.short_weight
