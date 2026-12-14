import LocalRecurrenceEuler

/-!
# The elliptic prime-power recurrence from the Euler factors

Tate's stopping conditions are insensitive to completing the local ring at a
rational prime. This identifies the support of the algorithmic conductor used
for the level with the primes where the quadratic term of the local polynomial
vanishes. Reading the reciprocal series now gives the recurrence at every prime.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField WeierstrassCurve
open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing
open TwistCoefficients Rat.HeightOneSpectrum PowerSeries
attribute [local instance 2000] HeightOneSpectrum.instAlgebraAdicCompletion

private theorem uniformizer_completion (v : HeightOneSpectrum (𝓞 ℚ)) :
    Irreducible (Ideal.absNorm v.asIdeal : v.adicCompletionIntegers ℚ) := by
  have hv := HeightOneSpectrum.adicCompletionIntegers.integers ℚ v
  have hval : Valued.v (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)
      (Ideal.absNorm v.asIdeal : v.adicCompletionIntegers ℚ)) = WithZero.exp (-1 : ℤ) := by
    rw [map_natCast, ← map_natCast (algebraMap ℚ (v.adicCompletion ℚ)),
      absNorm_asIdeal]
    exact (v.valuedAdicCompletion_eq_valuation' (natGenerator v : ℚ)).trans
      (valuation_natGenerator v)
  apply (irreducible_iff_uniformizer _).mpr
  refine le_antisymm (fun x hx => Ideal.mem_span_singleton.mpr (hv.le_iff_dvd.mp ?_)) ?_
  · rw [hval]
    apply (WithZero.lt_mul_exp_iff_le (by simp)).mp
    rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]
    exact lt_of_le_of_ne (hv.map_le_one x) fun h =>
      (IsLocalRing.mem_maximalIdeal x).mp hx (hv.isUnit_iff_valuation_eq_one.mpr h)
  · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      hv.isUnit_iff_valuation_eq_one, hval]
    simp

private theorem map_pow_dvd {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] (f : R →+* S) {π : R} (hπ : Irreducible π)
    (hπ' : Irreducible (f π)) (n : ℕ) (x : R) : f π ^ n ∣ f x ↔ π ^ n ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨m, hm⟩ := associated_pow_irreducible hx hπ
  rw [(hm.map f).dvd_iff_dvd_right, hm.dvd_iff_dvd_right, map_pow,
    pow_dvd_pow_iff hπ'.ne_zero hπ'.not_isUnit, pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit]

/-- A map between discrete valuation rings carrying a uniformizer to a
uniformizer preserves the stopping symbol of a minimal equation. -/
private theorem symbol_map {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [PerfectField (IsLocalRing.ResidueField R)] [PerfectField (IsLocalRing.ResidueField S)]
    {K L : Type*} [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra S L] [IsFractionRing S L] [Algebra K L] (f : R →+* S)
    (hf : (algebraMap K L).comp (algebraMap R K) = (algebraMap S L).comp f)
    {π : R} (hπ : Irreducible π) (hπ' : Irreducible (f π))
    (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.baseChange L).reductionSymbol S = W.reductionSymbol R := by
  obtain ⟨V, D, ϖ, -, hD, hϖ, hs⟩ := W.exists_isTateTerminal_reductionSymbol R
  have hϖ' := ((associated_of_irreducible R hπ hϖ).map f).irreducible hπ'
  have hs' := (isTateTerminal_map_iff f (map_pow_dvd f hϖ hϖ')).mpr hs
  have he : D.baseChange L • W.baseChange L = (V.map f).baseChange L := by
    rw [baseChange_smul_baseChange, hD]
    simp only [baseChange, WeierstrassCurve.map_map, hf]
  exact reductionSymbol_eq_of_isTateTerminal _ he hϖ' hs'

theorem prime_dvd_conductor_iff_bad (E : ShortCurve) (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal ∣ conductor E ↔
    ¬ ((E.model⁄(v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  obtain ⟨w, hw⟩ : ∃ w : HeightOneSpectrum ℤ,
      w.asIdeal = Ideal.span {(Ideal.absNorm v.asIdeal : ℤ)} :=
    ⟨.ofPrime (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp (prime_norm v))),
      HeightOneSpectrum.ofPrime_asIdeal _⟩
  have hu (x : w.asIdeal.primeCompl) :
      IsUnit (Int.castRingHom (v.adicCompletionIntegers ℚ) x) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, Int.coe_castRingHom, map_intCast, Ne,
      prime_field_cast_zero_iff (prime_norm v) (residue_card v)]
    exact fun h => (Ideal.mem_primeCompl_iff.mp x.2)
      ((congrArg (fun I : Ideal ℤ => (x : ℤ) ∈ I) hw).mpr (Ideal.mem_span_singleton.mpr h))
  let f : Localization.AtPrime w.asIdeal →+* ↥(v.adicCompletionIntegers ℚ) := IsLocalization.lift hu
  have hπ := w.irreducible_natCast_localizationAtPrime (prime_norm v)
    (by rw [hw]; exact Ideal.subset_span (by simp))
  have hπ' : Irreducible (f (Ideal.absNorm v.asIdeal)) := by
    rw [map_natCast]
    exact uniformizer_completion v
  have hs := symbol_map (L := v.adicCompletion ℚ) f
    (IsLocalization.ringHom_ext w.asIdeal.primeCompl (Subsingleton.elim _ _)) hπ hπ' E.model
  rw [← reductionSymbol_eq_I_zero_iff, hs, reductionSymbol_eq_I_zero_iff, conductor,
    ← pow_one (Ideal.absNorm v.asIdeal), pow_dvd_absNorm_algorithmicConductor_iff hw]
  exact E.model.algorithmicOggExponent_pos_iff

private theorem series_relation (f : PowerSeries ℤ) (a b : ℤ)
    (h : (1 - C a * X + C b * X ^ 2) * f = 1) :
    coeff 1 f = a ∧ ∀ k : ℕ,
      coeff (k + 2) f = a * coeff (k + 1) f - b * coeff k f := by
  have h₀ : coeff 0 f = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    simpa using congrArg constantCoeff h
  rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc] at h
  constructor
  · have hh := congrArg (coeff 1) h
    rw [map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul' f 2 1,
      coeff_succ_X_mul 0 f, h₀, coeff_one] at hh
    simpa [sub_eq_zero] using hh
  · intro k
    have hh := congrArg (coeff (k + 2)) h
    rw [map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul f 2 k,
      coeff_succ_X_mul (k + 1) f, coeff_one, ite_eq_right (by omega)] at hh
    linear_combination hh

/-- The inverse local polynomial identity, with the level controlling its degree. -/
private theorem curve_series (E : ShortCurve) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (1 - C (((E.model⁄(v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).reduction (v.adicCompletionIntegers ℚ)).frobeniusTrace * X +
      C (if Ideal.absNorm v.asIdeal ∣ conductor E then (0 : ℤ)
        else (Ideal.absNorm v.asIdeal : ℤ)) * X ^ 2) *
      (E.model⁄(v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ) = 1 := by
  let W := E.model⁄(v.adicCompletion ℚ)
  let R := v.adicCompletionIntegers ℚ
  have h := PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1
    (constantCoeff_localPolynomial R W)
  change (W.localPolynomial R : PowerSeries ℤ) * W.localPowerSeries R = 1 at h
  rw [polynomial_chosen, residuePolynomial, reduction_Δ_eq_zero_iff] at h
  dsimp only [W, R] at h
  rw [← prime_dvd_conductor_iff_bad, residue_card] at h
  by_cases hbad : Ideal.absNorm v.asIdeal ∣ conductor E <;> simpa [hbad] using h

/-- At every rational place the prime coefficient is the trace of the reduced
minimal equation. In the singular cases the trace counts the full cubic. -/
theorem curve_prime_at (E : ShortCurve) (v : HeightOneSpectrum (𝓞 ℚ)) :
    E.model.LFunction (Ideal.absNorm v.asIdeal) =
      (((E.model⁄(v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).frobeniusTrace := by
  have h := curve_power E v 1
  rw [pow_one] at h
  exact h.trans (series_relation _ _ _ (curve_series E v)).1

/-- The unique rational place over a prime number. -/
def primePlace (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  (primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩

theorem primePlace_norm (p : ℕ) (hp : p.Prime) :
    Ideal.absNorm (primePlace p hp).asIdeal = p := by
  rw [absNorm_asIdeal]
  exact congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩)

/-- The reduction of a minimal equation at the prime over `p`. -/
def primeReduction (E : ShortCurve) (p : ℕ) (hp : p.Prime) :
    WeierstrassCurve (IsLocalRing.ResidueField ((primePlace p hp).adicCompletionIntegers ℚ)) :=
  let v := primePlace p hp
  ((E.model⁄(v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
    (v.adicCompletionIntegers ℚ)

theorem curve_prime (E : ShortCurve) (p : ℕ) (hp : p.Prime) :
    E.model.LFunction p = (primeReduction E p hp).frobeniusTrace := by
  have h := curve_prime_at E (primePlace p hp)
  rw [primePlace_norm] at h
  exact h

/-- The elliptic prime-power recurrence at all primes, including the bad ones. -/
theorem curve_recurrence (E : ShortCurve) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    E.model.LFunction (p ^ (k + 2)) =
      E.model.LFunction p * E.model.LFunction (p ^ (k + 1)) -
        (if p ∣ conductor E then (0 : ℤ) else (p : ℤ)) * E.model.LFunction (p ^ k) := by
  obtain ⟨v, rfl⟩ := exists_absNorm_eq hp
  rw [curve_power E v (k + 2), curve_prime_at E v, curve_power E v (k + 1), curve_power E v k]
  exact (series_relation _ _ _ (curve_series E v)).2 k

#print axioms prime_dvd_conductor_iff_bad
#print axioms curve_prime
#print axioms curve_recurrence

end PrimeTwists.Canonical
