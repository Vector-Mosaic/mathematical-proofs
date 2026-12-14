module

public import PrimeTwists.TwistCoefficientsConductor

@[expose] public section

/-!
# Odd bad primes of the negative twist

Where two is a unit the integral twisting parameters `(1,1/2)` have discriminant
`-1`. Twisting a good equation by these parameters preserves its discriminant.
Using the support of Tate's conductor gives the assertion for the original
short equations, regardless of their minimality.
-/

namespace PrimeTwists

open WeierstrassCurve IsDedekindDomain

namespace TwistCoefficients

/-- A good equation over a discrete valuation ring in ℚ with two invertible
gives a good equation after twisting by minus one. -/
theorem good_neg_twist (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R ℚ] [IsFractionRing R ℚ] (h2 : IsUnit (2 : R))
    (W : WeierstrassCurve ℚ) (hg : W.HasGoodReduction R) :
    (W.quadraticTwistOf 1 (2 : ℚ)⁻¹).HasGoodReduction R := by
  have := hg.toIsMinimal
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h2
  have hu' : algebraMap R ℚ u = (2 : ℚ)⁻¹ := by
    have h := congrArg (algebraMap R ℚ) hu
    rw [map_mul, map_ofNat, map_one] at h
    linarith
  have hb : ((integralModel R W).quadraticTwistOf 1 u).baseChange ℚ =
      W.quadraticTwistOf 1 (2 : ℚ)⁻¹ := by
    rw [baseChange_quadraticTwistOf, baseChange_integralModel_eq, map_one, hu']
  have : WeierstrassCurve.IsIntegral R (W.quadraticTwistOf 1 (2 : ℚ)⁻¹) :=
    ⟨⟨_, hb.symm⟩⟩
  have hd : (1 : R) ^ 2 - 4 * u = -1 := by linear_combination -2 * hu
  rw [hasGoodReduction_iff_isUnit_integralModel_Δ, integralModel_eq_of_baseChange_eq hb,
    Δ_quadraticTwistOf, hd, show (-1 : R) ^ 6 = 1 by ring, one_mul]
  exact (hasGoodReduction_iff_isUnit_integralModel_Δ R W).mp hg

private theorem two_unit_localization {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    {v : HeightOneSpectrum ℤ} (hv : v.asIdeal = Ideal.span {(p : ℤ)}) :
    IsUnit (2 : Localization.AtPrime v.asIdeal) := by
  have hn : (2 : ℤ) ∈ v.asIdeal.primeCompl := by
    rw [Ideal.mem_primeCompl_iff, hv, Ideal.mem_span_singleton]
    exact_mod_cast (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr ho
  simpa using IsLocalization.map_units (Localization.AtPrime v.asIdeal)
    (⟨2, hn⟩ : v.asIdeal.primeCompl)

private theorem norm_dvd_iff_bad (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {p : ℕ} {v : HeightOneSpectrum ℤ} (hv : v.asIdeal = Ideal.span {(p : ℤ)}) :
    p ∣ Ideal.absNorm (W.algorithmicConductor ℤ) ↔
      ¬ (W.minimal (Localization.AtPrime v.asIdeal)).HasGoodReduction
        (Localization.AtPrime v.asIdeal) := by
  rw [← pow_one p, pow_dvd_absNorm_algorithmicConductor_iff hv]
  exact W.algorithmicOggExponent_pos_iff

end TwistCoefficients

namespace ShortCurve

open TwistCoefficients

theorem model_negTwist (E : ShortCurve) :
    E.negTwist.model = E.model.quadraticTwistOf 1 (2 : ℚ)⁻¹ := by
  ext <;> simp only [negTwist, model, twist, a₁_quadraticTwistOf, a₂_quadraticTwistOf,
    a₃_quadraticTwistOf, a₄_quadraticTwistOf, a₆_quadraticTwistOf] <;> ring

/-- The negative twist has no new odd bad prime. -/
theorem negTwist_support (E : ShortCurve) {p : ℕ}
    (hp : p ∈ (Ideal.absNorm (E.negTwist.model.algorithmicConductor ℤ)).primeFactors) :
    p = 2 ∨ p ∈ (Ideal.absNorm (E.model.algorithmicConductor ℤ)).primeFactors := by
  by_cases ho : p = 2
  · exact .inl ho
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {(p : ℤ)} :=
    ⟨.ofPrime (Ideal.prime_span_singleton_iff.2 (Nat.prime_iff_prime_int.1 hprime)),
      HeightOneSpectrum.ofPrime_asIdeal _⟩
  refine .inr (Nat.mem_primeFactors.mpr ⟨hprime, ?_,
    Ideal.absNorm_eq_zero_iff.not.mpr (algorithmicConductor_ne_bot ℤ E.model)⟩)
  rw [norm_dvd_iff_bad E.model hv]
  intro hg
  apply (norm_dvd_iff_bad E.negTwist.model hv).mp hd
  have h2 := two_unit_localization hprime ho hv
  have ht := (good_neg_twist _ h2 _ hg).hasGoodReduction_minimal (Localization.AtPrime v.asIdeal)
  obtain ⟨C, hC⟩ := E.model.exists_smul_eq_minimal (Localization.AtPrime v.asIdeal)
  obtain ⟨D, hD⟩ := twist_change E.model C (2 : ℚ)⁻¹
  rw [hC] at hD
  rw [model_negTwist, ← hasGoodReduction_minimal_smul_iff _ D, hD]
  exact ht

/-- The odd prime supports of both conductors agree. -/
theorem negTwist_support_iff (E : ShortCurve) {p : ℕ} (ho : p ≠ 2) :
    p ∈ (Ideal.absNorm (E.negTwist.model.algorithmicConductor ℤ)).primeFactors ↔
      p ∈ (Ideal.absNorm (E.model.algorithmicConductor ℤ)).primeFactors := by
  refine ⟨fun hp => (E.negTwist_support hp).resolve_left ho, fun hp => ?_⟩
  have he : E.negTwist.negTwist = E := by simp [negTwist, twist_twist]
  apply Or.resolve_left (E.negTwist.negTwist_support _) ho
  rwa [he]

#print axioms TwistCoefficients.good_neg_twist
#print axioms model_negTwist
#print axioms negTwist_support
#print axioms negTwist_support_iff

end ShortCurve

end PrimeTwists
