import IncidenceGramSchurBounds
import IncidenceGramSchurMinors

/-! # Rank-two incidence reduces to at most two integral quadrics

Fix the first three rows. Each of at most two pairs of integers gives
a linear and a quadratic equation on the last row. The same finite set
of pairs works for all last rows and all admissible shifts, including
irrational shifts. -/
noncomputable section
namespace TwoMarked.Incidence.Gram.Schur

theorem reduce {X : IMat} (h : Nice X) (hr : RankLe 2 X) :
    ∃ lm ∈ pairs (X 0) (X 1) (X 2), lm.1 ≠ 0 ∧
      C (X 0) (X 1) (X 2) lm.1 (X 3) = target (X 0) (X 1) (X 2) lm.1 lm.2 ∧
      D (X 0) (X 1) (X 3) (X 3) + E (X 0) (X 1) lm.1 (X 3) + offset (X 0) (X 1) lm.2 = 0 := by
  obtain ⟨s, hs, hr⟩ := hr
  obtain ⟨lm, hlm, hn, hp⟩ := project h.1 hs (leading hr)
  refine ⟨lm, hlm, hn, ?_, ?_⟩
  · have hm := hp _ _ _ (mixed hr)
    unfold C D target
    linear_combination hm
  · have ht := hp _ _ _ (trailing hr)
    unfold D E offset
    linear_combination ht

end TwoMarked.Incidence.Gram.Schur
