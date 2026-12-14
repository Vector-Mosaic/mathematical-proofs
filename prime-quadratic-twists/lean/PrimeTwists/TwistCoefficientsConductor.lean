module

public import PrimeTwists.TwistCoefficients
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor

@[expose] public section

/-!
# Coprimality with the conductor and the coefficient identity

TauCeti's algorithmic conductor uses the localizations of ℤ. Mathlib's elliptic
Euler product uses the completions of ℚ. The local map between their integer
rings carries a good equation over the localization to a good equation over
the completion. Only the prime support of the conductor enters this argument.
-/

noncomputable section

namespace PrimeTwists

open scoped NumberField WeierstrassCurve
open WeierstrassCurve IsDedekindDomain TauCeti

attribute [local instance 2000] HeightOneSpectrum.instAlgebraAdicCompletion

namespace TwistCoefficients

/-- An integral element outside the rational prime maps to a unit in the completed DVR. -/
private theorem unit_of_primeCompl (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum ℤ)
    (hw : w.asIdeal = Ideal.span {(Ideal.absNorm v.asIdeal : ℤ)})
    (x : w.asIdeal.primeCompl) :
    IsUnit (Int.castRingHom (v.adicCompletionIntegers ℚ) x) := by
  have hx := Ideal.mem_primeCompl_iff.mp x.2
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, Int.coe_castRingHom, map_intCast,
    Ne, prime_field_cast_zero_iff (prime_norm v) (residue_card v)]
  intro he
  exact hx ((congrArg (fun I : Ideal ℤ => (x : ℤ) ∈ I) hw).mpr (Ideal.mem_span_singleton.mpr he))

/-- Outside the conductor computed by Tate's algorithm, Mathlib's local factor is
computed from a model of good reduction over the completion. -/
theorem good_at_place (W : WeierstrassCurve ℚ) [W.IsElliptic] (v : HeightOneSpectrum (𝓞 ℚ))
    (h : ¬ Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (W.algorithmicConductor ℤ)) :
    ((W⁄(v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
      (v.adicCompletionIntegers ℚ) := by
  obtain ⟨w, hw⟩ : ∃ w : HeightOneSpectrum ℤ,
      w.asIdeal = Ideal.span {(Ideal.absNorm v.asIdeal : ℤ)} :=
    ⟨.ofPrime (Ideal.prime_span_singleton_iff.2 (Nat.prime_iff_prime_int.1 (prime_norm v))),
      HeightOneSpectrum.ofPrime_asIdeal _⟩
  have hl : (W.minimal (Localization.AtPrime w.asIdeal)).HasGoodReduction
      (Localization.AtPrime w.asIdeal) := by
    by_contra hb
    apply h
    have hd := map_dvd Ideal.absNorm ((W.dvd_algorithmicConductor_iff w).mpr hb)
    rw [hw, Ideal.absNorm_span_singleton] at hd
    simpa using hd
  let f : Localization.AtPrime w.asIdeal →+* ↥(v.adicCompletionIntegers ℚ) :=
    IsLocalization.lift (unit_of_primeCompl v w hw)
  let : Algebra (Localization.AtPrime w.asIdeal) (v.adicCompletionIntegers ℚ) := f.toAlgebra
  have hc := HasGoodReduction.baseChange (Localization.AtPrime w.asIdeal)
    (v.adicCompletionIntegers ℚ) (L := v.adicCompletion ℚ)
    (IsLocalization.ringHom_ext w.asIdeal.primeCompl (Subsingleton.elim _ _)) hl
  have hm := hc.hasGoodReduction_minimal (v.adicCompletionIntegers ℚ)
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal (Localization.AtPrime w.asIdeal)
  rwa [← hC, ← baseChange_smul_baseChange, hasGoodReduction_minimal_smul_iff] at hm

end TwistCoefficients

namespace ShortCurve

variable (E : ShortCurve) {d : ℤ}

/-- Coprimality with the conductor guarantees good reduction at every prime
dividing the twist parameter. -/
theorem goodAtDivisors_of_coprime
    (hc : Nat.Coprime d.natAbs (Ideal.absNorm (E.model.algorithmicConductor ℤ))) :
    E.GoodAtDivisors d := by
  intro v hv
  exact TwistCoefficients.good_at_place E.model v
    ((TwistCoefficients.prime_norm v).coprime_iff_not_dvd.mp
      (hc.of_dvd_left (Int.natCast_dvd.mp hv)))

/-- For an odd fundamental discriminant coprime to the algorithmic conductor,
the formal twisted coefficients agree at every index, without exceptions. -/
theorem twist_LFunction_of_coprime (hd : (d : ℚ) ≠ 0) (hsq : Squarefree d)
    (h4 : d ≡ 1 [ZMOD 4])
    (hc : Nat.Coprime d.natAbs (Ideal.absNorm (E.model.algorithmicConductor ℤ))) (n : ℕ) :
    (E.twist d hd).model.LFunction n = kroneckerSym d n * E.model.LFunction n :=
  E.twist_LFunction hd hsq h4 (E.goodAtDivisors_of_coprime hc) n

#print axioms TwistCoefficients.good_at_place
#print axioms goodAtDivisors_of_coprime
#print axioms twist_LFunction_of_coprime

end ShortCurve

end PrimeTwists

end
