import MaskAssembly
import IncidenceConclusion
import PowerRanges
import PowerReal

/-!
# The two-marked 2-Selmer mean

The statements are closed. The average is taken over ordered labels
with nonzero discriminant. Arbitrary fixed congruence restrictions occur
in the theorem, but only witnessed classes in the power-saving bound.
-/

namespace TwoMarked

/-- The main theorem, with the ordinary Selmer group at every label. -/
theorem exact_average : ExactAverage := by
  obtain ⟨K,hK,h⟩ := Incidence.flag_supports
  exact average_of_incidence hK h

/-- The weighted large-prime estimate on every fixed good cylinder. -/
theorem weighted_prime_tail : Power.WeightedTail := by
  obtain ⟨K,hK,h⟩ := Incidence.flag_supports
  exact Power.real_bound (Power.witness_of_flags hK h)

end TwoMarked

#print axioms TwoMarked.exact_average
#print axioms TwoMarked.weighted_prime_tail
