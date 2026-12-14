import ThirtyTwo

/-!
# The conductor of the congruent number curve

In the chart x = X + 1, y = Y + X the model has coefficients
[2, 2, 0, 2, 0]. Tate's algorithm stops at type III over the localization
at 2. Its discriminant is 2⁶, so the local conductor exponent is 5.
The original integral equation bounds the global conductor by divisibility.
-/

namespace PrimeTwists.Congruent

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
open scoped WeierstrassCurve

private theorem exponent_two (R : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R ℚ] [IsFractionRing R ℚ]
    [PerfectField (IsLocalRing.ResidueField R)] (h2 : Irreducible (2 : R)) :
    E.model.algorithmicOggExponent R = 5 := by
  let W : WeierstrassCurve R := ⟨2, 2, 0, 2, 0⟩
  let D : VariableChange ℚ := ⟨1, 1, 1, 0⟩
  have hD : D • E.model = W⁄ℚ := by
    ext <;> norm_num [D, W, E, ShortCurve.model, variableChange_def,
      WeierstrassCurve.baseChange, map_ofNat]
  have hb : W.b₈ = -(2:R)^2 := by
    simp only [W, b₈]
    ring
  have ht : W.IsTateTerminal 2 .III := by
    rw [isTateTerminal_III, hb, dvd_neg]
    refine ⟨⟨6, ?_⟩, dvd_zero _, dvd_refl _, dvd_zero _, ?_⟩
    · simp only [W, b₂]
      ring
    · rw [← addVal_le_iff_dvd, h2.addVal_pow, h2.addVal_pow]
      norm_num
  have : IsMinimal R (W⁄ℚ) := ht.isMinimal_baseChange h2
  have hd : W.Δ = (2:R)^6 := by
    simp only [Δ, W, b₂, b₄, b₆, b₈]
    ring
  have hv := E.model.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange R D hD
  rw [hd, h2.addVal_pow, Nat.cast_inj] at hv
  rw [algorithmicOggExponent, reductionSymbol_eq_of_isTateTerminal D hD h2 ht, hv]
  rfl

private theorem conductor_dvd : conductor E ∣ 64 := by
  have : E.model.IsIntegral ℤ := by
    refine ⟨⟨⟨0, 0, 0, -1, 0⟩, ?_⟩⟩
    ext <;> norm_num [E, ShortCurve.model, WeierstrassCurve.baseChange]
  have hd : algebraMap ℤ ℚ 64 = E.model.Δ := by
    rw [ShortCurve.discriminant]
    norm_num [E]
  rw [conductor, ← Int.natCast_dvd_natCast, ← Ideal.span_singleton_dvd_span_singleton_iff_dvd,
    Int.ideal_span_absNorm_eq_self]
  norm_num only [Nat.cast_ofNat]
  exact (E.model.algorithmicConductor_dvd_minimalDiscriminantIdeal (O := ℤ)).trans
    (minimalDiscriminantIdeal_dvd_span hd)

theorem conductor_eq : conductor E = 32 := by
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum ℤ, v.asIdeal = Ideal.span {((2:ℕ) : ℤ)} :=
    ⟨.ofPrime (Ideal.prime_span_singleton_iff.2 (Nat.prime_iff_prime_int.1 Nat.prime_two)),
      HeightOneSpectrum.ofPrime_asIdeal _⟩
  have h2 : Irreducible (2 : Localization.AtPrime v.asIdeal) := by
    exact_mod_cast v.irreducible_natCast_localizationAtPrime Nat.prime_two
      (by rw [hv]; exact Ideal.subset_span (Set.mem_singleton _))
  have h (n : ℕ) : 2^n ∣ conductor E ↔ n ≤ 5 := by
    rw [conductor, pow_dvd_absNorm_algorithmicConductor_iff hv, exponent_two _ h2]
  have h₅ := (h 5).mpr le_rfl
  have h₆ := mt (h 6).mp (by decide)
  have hu := Nat.le_of_dvd (by decide) conductor_dvd
  norm_num at h₅ h₆
  omega

#print axioms conductor_eq

end PrimeTwists.Congruent
