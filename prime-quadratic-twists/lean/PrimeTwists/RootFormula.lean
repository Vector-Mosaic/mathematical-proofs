module

public import PrimeTwists.TwistCoefficientsConductor
public import PrimeTwists.OddCharacter
public import PrimeTwists.FrickeTwist
public import PrimeTwists.Modularity

@[expose] public section

/-!
# Root numbers of odd quadratic twists

Twisting the modular form of the original curve gives a form with the positive
coefficients of the twisted curve, including at bad primes. The Fricke eigenvalue
is determined by these coefficients and the first is one. The comparison allows
the two forms to have different levels, so it requires no conductor formula
for the twisted curve.
-/

namespace PrimeTwists

open TauCeti UpperHalfPlane

variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ}

/-- The Fricke comparison for a single odd fundamental discriminant and a curve
with good reduction at its prime divisors. -/
theorem ModularInput.root_kronecker (h : ModularInput N w) (E : ShortCurve) {d : ℤ}
    (hd : (d : ℚ) ≠ 0) (hsq : Squarefree d) (h4 : d ≡ 1 [ZMOD 4])
    (hc : d.gcd (N E) = 1) (hg : E.GoodAtDivisors d) :
    (w (E.twist d hd) : ℤ) = (w E : ℤ) * kroneckerSym d (-(N E : ℤ)) := by
  obtain ⟨hE, f, hf, hq, hw⟩ := h E
  obtain ⟨hT, g, _, hq', hw'⟩ := h (E.twist d hd)
  let : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr (by exact_mod_cast hd)⟩
  obtain ⟨hp, hχ, hcop, _⟩ := genusChar_twist_data hsq h4 hc
  obtain ⟨G, hG, hfr⟩ := exists_fricke_twist f hf hw (genusChar h4) hp hχ hcop
  obtain ⟨s, hs, hvalue⟩ := genusChar_twist_sign (w E) hsq h4 hc
  rw [hvalue] at hfr
  have heq (n : ℕ) (hn : n ≠ 0) : (qExpansion 1 g).coeff n = (qExpansion 1 G).coeff n := by
    rw [hq' n hn, E.twist_LFunction hd hsq h4 hg n, Int.cast_mul, hG, hq n hn]
    rw [← genusChar_apply h4, Int.cast_natCast]
  have hone := qExpansion_coeff_one_of_modular_coefficients g _ hq'
  have hsgn := fricke_sign_unique g G hw' hfr heq (hone.trans_ne one_ne_zero)
  rw [hsgn, hs]

/-- Modularity at the conductor computed by Tate's algorithm gives the odd
root-number rule used to pair signed squarefree twists. -/
theorem ModularInput.rootRule (h : ModularInput N w)
    (hN : ∀ E : ShortCurve, N E = Ideal.absNorm (E.model.algorithmicConductor ℤ))
    (E : ShortCurve) : Seed.OddRootTwistRule E (N E) w := by
  apply Seed.OddRootTwistRule.of_kronecker (h E).choose.out
  intro d hd hsq h4 hc
  apply h.root_kronecker E hd hsq h4 hc
  apply E.goodAtDivisors_of_coprime
  rw [← hN E]
  exact hc

#print axioms ModularInput.root_kronecker
#print axioms ModularInput.rootRule

end PrimeTwists
