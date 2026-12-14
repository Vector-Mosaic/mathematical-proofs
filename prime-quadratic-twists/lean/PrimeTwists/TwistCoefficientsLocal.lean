module

public import PrimeTwists.TwistCoefficientsModel
public import PrimeTwists.TwistCoefficientsEuler

@[expose] public section

/-!
# Euler factors of a quadratic twist

The linear coefficient is the trace obtained by counting all solutions of the reduced
equation. The quadratic term is present exactly at smooth reduction. These descriptions
are invariant under a change of minimal model.
-/

noncomputable section

namespace PrimeTwists.TwistCoefficients

open scoped Classical
open WeierstrassCurve TauCeti PowerSeries

section Residue

variable {F : Type*} [Field F] [Finite F]

/-- The local polynomial written directly in terms of a reduced minimal equation. -/
def residuePolynomial (W : WeierstrassCurve F) : PowerSeries ℤ :=
  1 - C W.frobeniusTrace * X +
    if W.Δ = 0 then 0 else C (Nat.card F : ℤ) * X ^ 2

private theorem residuePolynomial_change (W : WeierstrassCurve F) (D : VariableChange F) :
    residuePolynomial (D • W) = residuePolynomial W := by
  simp only [residuePolynomial, variableChange_frobeniusTrace, variableChange_Δ, mul_eq_zero,
    pow_eq_zero_iff (by norm_num : (12 : ℕ) ≠ 0), D.u⁻¹.ne_zero, false_or]

private theorem rescale_constant (a b : ℤ) : rescale a (C b) = C b :=
  congrArg (fun f : ℤ →+* PowerSeries ℤ => f b) (Subsingleton.elim ((rescale a).comp C) C)

theorem symbol_zero_iff {p : ℕ} (hp : p.Prime) (d : ℤ) :
    kroneckerSym d p = 0 ↔ (p : ℤ) ∣ d := by
  rw [kroneckerSym_eq_zero_iff, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast,
    Ne, ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not,
    Int.natCast_dvd]

theorem prime_field_cast_zero_iff {p : ℕ} (hp : p.Prime) (hcard : Nat.card F = p) (d : ℤ) :
    (d : F) = 0 ↔ (p : ℤ) ∣ d := by
  let : Fintype F := Fintype.ofFinite F
  let e := ZMod.ringEquivOfPrime F hp (Nat.card_eq_fintype_card.symm.trans hcard)
  rw [← map_intCast e, map_eq_zero_iff _ e.injective, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem residuePolynomial_twist (W : WeierstrassCurve F) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card F = p) {n d : ℤ} (he : d = 1 - 4 * n) :
    residuePolynomial (W.quadraticTwistOf 1 n) =
      rescale (kroneckerSym d p) (residuePolynomial W) := by
  rw [residuePolynomial, residuePolynomial, trace_twist W hp hcard he,
    Δ_quadraticTwistOf, twist_parameter F he, map_add, map_sub, map_one, map_mul C,
    map_mul (rescale _), rescale_constant, rescale_X]
  congr 1
  · ring
  have hz := (prime_field_cast_zero_iff hp hcard d).trans (symbol_zero_iff hp d).symm
  by_cases hd : kroneckerSym d p = 0
  · rw [hz.mpr hd, hd, zero_pow (by decide : (6 : ℕ) ≠ 0), zero_mul, ite_eq_left rfl]
    split <;> simp
  have hu : (d : F) ≠ 0 := mt hz.mp hd
  have hs : kroneckerSym d p ^ 2 = 1 := by
    rcases (kroneckerSym_trichotomy d p).resolve_left hd with h | h <;> norm_num [h]
  by_cases h : W.Δ = 0
  · simp [h]
  rw [ite_eq_right (mul_ne_zero (pow_ne_zero _ hu) h), ite_eq_right h,
    map_mul, rescale_constant, map_pow, rescale_X, mul_pow, ← map_pow C, hs, map_one, one_mul]

end Residue

section Local

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Finite (IsLocalRing.ResidueField R)]

theorem polynomial_chosen (W : WeierstrassCurve K) :
    (W.localPolynomial R : PowerSeries ℤ) = residuePolynomial ((W.minimal R).reduction R) := by
  rw [residuePolynomial, reduction_Δ_eq_zero_iff]
  by_cases hg : (W.minimal R).HasGoodReduction R
  · rw [ite_eq_right (not_not.mpr hg), localPolynomial_eq_of_hasGoodReduction R W hg]
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, Polynomial.coe_one, Polynomial.coe_pow]
  rw [ite_eq_left hg, localPolynomial_eq_of_not_hasGoodReduction R W hg, add_zero]
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_one]

/-- A local polynomial may be computed from any minimal equation in the orbit. -/
theorem polynomial_at_model (W : WeierstrassCurve K) [W.IsElliptic]
    {V : WeierstrassCurve K} [IsMinimal R V] (C : VariableChange K) (hC : C • W = V) :
    (W.localPolynomial R : PowerSeries ℤ) = residuePolynomial (V.reduction R) := by
  obtain ⟨D, hD⟩ := exists_smul_minimal_eq_of_smul_eq R C hC
  obtain ⟨J, hJ⟩ := exists_smul_reduction_eq_of_isMinimal_smul R D hD
  rw [polynomial_chosen, ← hJ, residuePolynomial_change]

/-- Rescaling the local polynomial works at all reduction types as soon as the
twist of the original minimal model is minimal. -/
theorem polynomial_twist (W : WeierstrassCurve K) [W.IsElliptic]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card (IsLocalRing.ResidueField R) = p)
    {n d : ℤ} (he : d = 1 - 4 * n) (hd : (d : K) ≠ 0)
    (hm : IsMinimal R ((W.minimal R).quadraticTwistOf 1 n)) :
    ((W.quadraticTwistOf 1 n).localPolynomial R : PowerSeries ℤ) =
      rescale (kroneckerSym d p) (W.localPolynomial R) := by
  have : (W.quadraticTwistOf 1 n).IsElliptic :=
    W.isElliptic_quadraticTwistOf 1 n (by rwa [twist_parameter K he])
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
  obtain ⟨D, hD⟩ := twist_change W C (n : K)
  rw [hC] at hD
  rw [polynomial_at_model R _ D hD, polynomial_chosen, twist_reduction,
    residuePolynomial_twist _ hp hcard he]

end Local

#print axioms residuePolynomial_twist
#print axioms polynomial_at_model
#print axioms polynomial_twist

end PrimeTwists.TwistCoefficients

end
