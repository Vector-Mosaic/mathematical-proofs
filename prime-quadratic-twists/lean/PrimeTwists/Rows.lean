module

public import Mathlib

@[expose] public section

/-!
# Coefficients on one simultaneous prime-eigenline

This formulation uses only prime-index Hecke operators. The expression
at a multiple of p is required as well. This is the case that propagates
information through the repeated prime divisors of a minimizing index.
-/
namespace PrimeTwists

def IsHeckeRow {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) (F t : ℕ → ℂ) : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ h : p.Coprime N, ∀ n : ℕ, n ≠ 0 →
    F (p * n) = t p * F n -
      (if p ∣ n then (p : ℂ) * (χ (ZMod.unitOfCoprime p h) : ℂ) * F (n / p) else 0)

/-- The two finite-order characters are given at the raised level. -/
def IsEisensteinTrace {N : ℕ} (χ : (ZMod N)ˣ →* ℂˣ) (t : ℕ → ℂ) : Prop :=
  ∃ α β : (ZMod N)ˣ →* ℂˣ, α * β = χ ∧
    ∀ (p : ℕ), p.Prime → ∀ h : p.Coprime N,
      t p = (α (ZMod.unitOfCoprime p h) : ℂ) + p * (β (ZMod.unitOfCoprime p h) : ℂ)

end PrimeTwists
