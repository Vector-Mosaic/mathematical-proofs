module

public import PrimeTwists.Main
public import PrimeTwists.ExactTransfer

@[expose] public section

/-!
# Prime quadratic twists of minimal rank in prescribed local square classes

Conditional formalization. These three theorems display the six external
inputs explicitly. The reduction model and height formula must use the
same collection C of CM points. The remaining inputs and conclusions
are independent of the choice of C.
-/

namespace PrimeTwists
open scoped WeierstrassCurve

variable (C : CMCollection)
  (newform : EllipticModularity conductor)
  (deligne : Deligne ComplexAdic.embedding)
  (reduction : ReductionInput conductor C)
  (split : Seed.SplitNonvanishing conductor)
  (height : Rankin.HeightFormula conductor C)
  (low : RankZeroOne)

include newform deligne reduction split height low

/-- Theorem 1.1. The local units are arbitrary. The root number is stated
via the functional equation of the continued Hasse–Weil series. -/
theorem prescribed_prime_twists (E : ShortCurve)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (hN : (conductor E).primeFactors ⊆ S) (v : Seed.PadicUnits S hS) :
    ∃ w₀ : ℤˣ,
      (∀ (m : ℕ) (hm : (m : ℚ) ≠ 0), Squarefree m → Seed.AtUnits S hS v m →
        HasRootNumber (E.twist m hm) (conductor (E.twist m hm)) w₀) ∧
      ChebotarevClass (fun p => Seed.AtUnits S hS v p ∧ ∃ hp : p.Prime,
        Ranks (E.primeTwist p hp) (minimumRank (w₀ : ℤ))) :=
  Inputs.at_units (C := C) ⟨newform, deligne, reduction, split, height, low⟩ E S h2 hS hN v

/-- Corollary 1.2. For each rank choose the sign before ranging over
the primes of the witnessing class. -/
theorem fixed_sign_prime_twists (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedClasses (ShortCurve.ofWeierstrass W) :=
  Inputs.signed_classes (C := C) ⟨newform, deligne, reduction, split, height, low⟩ _

/-- The two positive proportions of Kriz–Li, Conjecture 1.1. -/
theorem signed_prime_twists (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    SignedSilverman (ShortCurve.ofWeierstrass W) :=
  conditional_silverman (C := C) ⟨newform, deligne, reduction, split, height, low⟩ W

#print SignedSilverman
#check prescribed_prime_twists
#check fixed_sign_prime_twists
#check signed_prime_twists
#check ChebotarevClass.density
#print axioms prescribed_prime_twists
#print axioms fixed_sign_prime_twists
#print axioms signed_prime_twists
#print axioms ChebotarevClass.density

/- Proposition 6.1, by compactness without discretizing the coefficient field. -/
#check exact_prime_transfer
#print axioms exact_prime_transfer

end PrimeTwists
