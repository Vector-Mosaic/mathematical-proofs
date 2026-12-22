import ClassBoundGenerator

/-!
# A point estimate used on the norm curves

The field is supplied by a primitive root of the short cubic. This avoids
having to choose a common algebraic closure and transport class groups.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound

variable {K : Type*} [Field K] [NumberField K]


def PointBound (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 3 →
    ∀ (H : ℝ) (A B : ℤ), 1 ≤ H → |(A:ℝ)| ≤ H^4 → |(B:ℝ)| ≤ H^6 →
      (∃ θ : K, θ^3 + (A:K)*θ + B = 0 ∧ Algebra.adjoin ℚ ({θ}:Set K) = ⊤) →
      ∀ (s : Finset (ℤ × ℤ)),
        (∀ z ∈ s, z.2^2 = z.1^3+A*z.1+B ∧ |(z.1:ℝ)| ≤ H^2 ∧ |(z.2:ℝ)| ≤ H^3) →
        (s.card : ℝ) ≤ C * H^ε * (h₂ K:ℝ)^(0.4015:ℝ)

def PointsBound : Prop := ∀ {ε : ℝ}, 0 < ε → PointBound ε

def Pointwise : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 3 → (h₂ K:ℝ) ≤ C * D K ^ (0.2785:ℝ)

end TwoMarked.ClassBound
