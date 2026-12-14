module

public import PrimeTwists.Frobenius
public import PrimeTwists.Rows

@[expose] public section

/-!
# Integral two-dimensional representations attached to a prime trace

All comparisons use the chosen embedding of complex coefficients. The
entries are integral before taking the trace and determinant.
-/

namespace PrimeTwists

/-- A continuous integral representation with the specified trace and
determinant at every prime away from the level. -/
def Attached {N : ℕ} (ι : ℂ →+* ℂ_[2]) (χ : (ZMod N)ˣ →* ℂˣ) (t : ℕ → ℂ) : Prop :=
  ∃ ρ : GQ →* Matrix (Fin 2) (Fin 2) 𝓞_ℂ_[2],
    (∀ i j, Continuous (fun g => ρ g i j)) ∧
    ∀ p : ℕ, p.Prime → ∀ h : p.Coprime N,
      ((ρ (frob p)).trace : ℂ_[2]) = ι (t p) ∧
      ((ρ (frob p)).det : ℂ_[2]) = ι (p * (χ (ZMod.unitOfCoprime p h) : ℂ))

#print axioms Attached

end PrimeTwists
