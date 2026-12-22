import TransferenceConicBounds
import IncidencePell

/-! # Uniform count for nonsingular integral affine conics -/

namespace TwoMarked.Incidence.Conic

theorem count (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 1 ≤ R → ∀ a b c d e f : ℤ,
      |a| ≤ (R:ℤ) → |b| ≤ (R:ℤ) → |c| ≤ (R:ℤ) → |d| ≤ (R:ℤ) →
      |e| ≤ (R:ℤ) → |f| ≤ (R:ℤ) → a*c-b^2 ≠ 0 →
      4*(a*c-b^2)*f-c*d^2+2*b*d*e-a*e^2 ≠ 0 →
      ∀ S : Finset (ℤ × ℤ), (∀ x ∈ S, |x.1| ≤ (R:ℤ) ∧ |x.2| ≤ (R:ℤ) ∧
        a*x.1^2+2*b*x.1*x.2+c*x.2^2+d*x.1+e*x.2+f=0) →
        (S.card:ℝ) ≤ C*(R:ℝ)^ε :=
  count_of_pell (by intro δ h; exact Pell.count h) ε hε

end TwoMarked.Incidence.Conic

#print axioms TwoMarked.Incidence.Conic.count
