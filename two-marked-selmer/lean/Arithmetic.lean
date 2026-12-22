import PackingPoints
import UpperFieldEstimate

/-! # Integral points, class groups and the exceptional Selmer weights

The rank estimate depends on the actual 2-torsion class group. It can
be applied to norm curves before we bound that class group.
-/
noncomputable section
open NumberField TwoMarked.ClassBound
namespace TwoMarked.Arithmetic

theorem cubic_input : UpperBound.CubicInput :=
  UpperBound.cubic_input_of_field_bound pointwise_bound

theorem cubic_two_torsion : ∃ C : ℝ, 0 < C ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
      (Nat.card (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker : ℝ) ≤
        C * ((NumberField.discr K).natAbs : ℝ) ^ (0.2785 : ℝ) :=
  pointwise_bound

end TwoMarked.Arithmetic

#print axioms TwoMarked.Arithmetic.cubic_two_torsion
#print axioms TwoMarked.Arithmetic.cubic_input
