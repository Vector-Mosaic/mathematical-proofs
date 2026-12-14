import MSetup
import MPOuter

/-! The expression after interchanging the two Dirichlet variables. -/
noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

variable (E : ShortCurve) (M : ℕ) [NeZero M]

def tailTerm (ψ : DirichletCharacter ℂ M) (r k : ℕ) (z t : ℂ) : ℂ :=
  if hk : Squarefree k ∧ (k*r).Coprime M ∧ r ≠ 0 then
    have : NeZero k := ⟨hk.1.ne_zero⟩
    modified E t (k*r^2) * ((k*r^2:ℕ):ℂ)^(-(1+z)) *
      (regL (twistCharacter ψ k) (1+t-z) * trim (twistCharacter ψ k) r (1+t-z))
  else 0

def innerN (ψ : DirichletCharacter ℂ M) (z t : ℂ) : ℂ :=
  ∑' r, ∑' k, tailTerm E M ψ r k z t

def secondSide (z t : ℂ) : ℂ :=
  secondFactor E M z t * ∑ ψ : DirichletCharacter ℂ M,
    (if ψ^2 = 1 then (1:ℂ) else 0) * innerN E M ψ z t

end PrimeTwists.Moment
