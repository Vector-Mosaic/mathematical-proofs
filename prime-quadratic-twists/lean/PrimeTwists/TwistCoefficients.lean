module

public import PrimeTwists.Silverman
public import PrimeTwists.TwistCoefficientsLocal
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.Valuation.Discrete.Order

@[expose] public section

/-!
# Formal Dirichlet coefficients of quadratic twists over the rationals

The only restriction on the curve is good reduction at the primes dividing the
odd fundamental discriminant. In particular the coefficient identity covers all
indices divisible by primes of bad reduction and by primes dividing the twist.
-/

noncomputable section

namespace PrimeTwists

open scoped NumberField WeierstrassCurve
open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain Rat.HeightOneSpectrum
open TauCeti ArithmeticFunction

-- Match the algebra structure in Mathlib's number-field definition of `LFunction`.
attribute [local instance 2000] HeightOneSpectrum.instAlgebraAdicCompletion

namespace TwistCoefficients

variable (v : HeightOneSpectrum (𝓞 ℚ))

theorem prime_norm : (Ideal.absNorm v.asIdeal).Prime := by
  rw [absNorm_asIdeal]
  exact prime_natGenerator v

theorem residue_card :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  exact (Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := ℚ)).toEquiv).symm

/-- The normalized valuation used for minimal equations agrees on the original
field with the valuation defining its completion. -/
theorem completed_valuation (d : ℤ) :
    (maximalIdeal (v.adicCompletionIntegers ℚ)).valuation (v.adicCompletion ℚ)
      (d : v.adicCompletion ℚ) = v.valuation ℚ (d : ℚ) := by
  have h := Valuation.eq_of_isEquiv_of_surjective
    ((maximalIdeal (v.adicCompletionIntegers ℚ)).valuation_surjective (v.adicCompletion ℚ))
    (v.valuedAdicCompletion_surjective ℚ)
    ((maximalIdeal_valuation_isEquiv (v.adicCompletionIntegers ℚ)).trans
      (Valuation.isEquiv_valuation_valuationSubring _).symm)
  rw [h, ← map_intCast (algebraMap ℚ (v.adicCompletion ℚ))]
  exact v.valuedAdicCompletion_eq_valuation' (d : ℚ)

theorem unit_at_place {d : ℤ} (h : ¬(Ideal.absNorm v.asIdeal : ℤ) ∣ d) :
    v.valuation ℚ (d : ℚ) = 1 := by
  have hu : v.valuation ℚ (d.natAbs : ℚ) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), v.valuation_eq_one_iff_notMem,
      natCast_mem_iff_absNorm_asIdeal_dvd]
    rwa [Int.natCast_dvd] at h
  rcases Int.natAbs_eq d with he | he
  · rw [he, Int.cast_natCast]
    exact hu
  rw [he, Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
  exact hu

/-- The local reciprocal series at a rational place. -/
theorem series_twist (W : WeierstrassCurve ℚ) [W.IsElliptic] {d n : ℤ}
    (hd : (d : ℚ) ≠ 0) (hsq : Squarefree d) (he : d = 1 - 4 * n)
    (hg : (Ideal.absNorm v.asIdeal : ℤ) ∣ d →
      ((W⁄(v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
        (v.adicCompletionIntegers ℚ)) :
    ((W.quadraticTwistOf 1 n)⁄(v.adicCompletion ℚ)).localPowerSeries
      (v.adicCompletionIntegers ℚ) =
    PowerSeries.rescale (kroneckerSym d (Ideal.absNorm v.asIdeal))
      ((W⁄(v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  rw [baseChange_quadraticTwistOf, map_one, map_intCast]
  apply series_of_polynomial
  apply polynomial_twist _ _ (prime_norm v) (residue_card v) he (by exact_mod_cast
    (show d ≠ 0 by exact_mod_cast hd))
  by_cases hv : (Ideal.absNorm v.asIdeal : ℤ) ∣ d
  · apply minimal_twist_good _ _ (hg hv) he
    rw [completed_valuation]
    exact exp_neg_one_le_valuation_intCast v hsq
  apply minimal_twist_unit _ _ he
  rw [completed_valuation]
  exact unit_at_place v hv

end TwistCoefficients

namespace ShortCurve

open TwistCoefficients

variable (E : ShortCurve) {d : ℤ}

/-- Good reduction at every prime dividing the twist parameter, measured on
the chosen minimal equations over the completions occurring in the Euler product. -/
def GoodAtDivisors (d : ℤ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal : ℤ) ∣ d →
    ((E.model⁄(v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ)

theorem model_twist_parameter (hd : (d : ℚ) ≠ 0) {n : ℤ} (he : d = 1 - 4 * n) :
    (E.twist d hd).model = E.model.quadraticTwistOf 1 n := by
  ext <;> simp only [model, twist, a₁_quadraticTwistOf, a₂_quadraticTwistOf,
    a₃_quadraticTwistOf, a₄_quadraticTwistOf, a₆_quadraticTwistOf, twist_parameter ℚ he] <;> ring

/-- Each Euler factor, with both the residue prime and the polynomial variable explicit. -/
theorem twist_localPowerSeries (hd : (d : ℚ) ≠ 0) (hsq : Squarefree d)
    (h4 : d ≡ 1 [ZMOD 4]) (hg : E.GoodAtDivisors d) (v : HeightOneSpectrum (𝓞 ℚ)) :
    ((E.twist d hd).model⁄(v.adicCompletion ℚ)).localPowerSeries
      (v.adicCompletionIntegers ℚ) =
    PowerSeries.rescale (kroneckerSym d (Ideal.absNorm v.asIdeal))
      ((E.model⁄(v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) := by
  obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp h4
  have he : d = 1 - 4 * n := by omega
  rw [model_twist_parameter E hd he]
  exact series_twist v E.model hd hsq he (hg v)

/-- Quadratic twisting multiplies every formal Dirichlet coefficient by the
Kronecker symbol. At zero both arithmetic functions vanish. -/
theorem twist_LFunction (hd : (d : ℚ) ≠ 0) (hsq : Squarefree d)
    (h4 : d ≡ 1 [ZMOD 4]) (hg : E.GoodAtDivisors d) (n : ℕ) :
    (E.twist d hd).model.LFunction n = kroneckerSym d n * E.model.LFunction n := by
  simp only [LFunction, localEulerFactor, residue_card]
  exact weight_eulerProduct d (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal)
    (fun v => (prime_norm v).one_lt) _ _
    (fun _ => constantCoeff_localPowerSeries _ _) (fun _ => constantCoeff_localPowerSeries _ _)
    (twist_localPowerSeries E hd hsq h4 hg) n

#print axioms model_twist_parameter
#print axioms twist_localPowerSeries
#print axioms twist_LFunction

end ShortCurve

end PrimeTwists

end
