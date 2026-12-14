module

public import PrimeTwists.Seed

@[expose] public section

/-!
# A single local square class with exactly the prescribed prime support

Use the CRT representative of the separate unit choices. The modulus
4 ∏_{p ∈ S} p contains the factor 8 since 2 belongs to S. Equality with
a nonzero Legendre symbol forces the variable input to be a unit at
every tested prime, so no coprimality restriction is lost in either
direction. The equivalence applies to arbitrary signed integers.
-/

namespace PrimeTwists.Seed

/-- Unit representatives exclude divisibility at all prescribed primes,
including the dyadic prime. -/
theorem Prescribed.avoids {S : Finset ℕ} {u : ℕ → ℕ} {d : ℤ} (h : Prescribed S u d)
    (hu : ∀ p ∈ S, (u p).Coprime p) : Avoids S d := by
  intro p hp hprime hpd
  let _ : Fact p.Prime := ⟨hprime⟩
  have hz : legendreSym p d = 0 :=
    (legendreSym.eq_zero_iff p d).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hpd))
  rw [h.2 p hp hprime, legendreSym.eq_zero_iff, Int.cast_natCast,
    ZMod.natCast_eq_zero_iff] at hz
  exact hprime.coprime_iff_not_dvd.mp (hu p hp).symm hz

/-- In the presence of a representative, the separate tests are equivalent
to membership in the same local square class as that representative. -/
theorem Prescribed.iff_localClass {S : Finset ℕ} {u : ℕ → ℕ} {a : ℤ}
    (ha : Prescribed S u a) (d : ℤ) : Prescribed S u d ↔ localClass S a d := by
  constructor
  · intro hd
    exact ⟨hd.1.trans ha.1.symm, fun p hp hp' =>
      (hd.2 p hp hp').trans (ha.2 p hp hp').symm⟩
  · intro hd
    exact ⟨hd.1.trans ha.1, fun p hp hp' =>
      (hd.2 p hp hp').trans (ha.2 p hp hp')⟩

/-- A modulus with a factor of eight and precisely the primes in S. -/
theorem exact_modulus (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime) :
    let M := 4 * ∏ p ∈ S, p
    M ≠ 0 ∧ 8 ∣ M ∧ M.primeFactors = S := by
  let M := 4 * ∏ p ∈ S, p
  have hM : M ≠ 0 :=
    mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero)
  have hd (p : ℕ) (hp : p ∈ S) : p ∣ ∏ q ∈ S, q :=
    Finset.dvd_prod_of_mem (fun q => q) hp
  refine ⟨hM, Nat.mul_dvd_mul_left 4 (hd 2 h2), ?_⟩
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hpM, _⟩
    rcases hp.dvd_mul.mp hpM with h | h
    · have he : p = 2 := Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two (m := 2) h
      exact he.symm ▸ h2
    · obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
      have he := (Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hpq
      exact he.symm ▸ hq
  · intro hp
    exact ⟨hS p hp, dvd_mul_of_dvd_right (hd p hp) 4, hM⟩

theorem exact_class_signed (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (u : ℕ → ℕ) (hu : ∀ p ∈ S, (u p).Coprime p) :
    ∃ (M : ℕ) (a : ℤ), M ≠ 0 ∧ 8 ∣ M ∧ M.primeFactors = S ∧ IsCoprime a (M : ℤ) ∧
      ∀ d : ℤ, Prescribed S u d ↔ d.natAbs.Coprime M ∧ localClass M.primeFactors a d := by
  obtain ⟨_, a, _, _, _, _, ha⟩ := combined_class S h2 hS u hu
  let M := 4 * ∏ p ∈ S, p
  obtain ⟨hM, h8, hsupport⟩ := exact_modulus S h2 hS
  have hc {d : ℤ} (h : Prescribed S u d) : d.natAbs.Coprime M := by
    apply Avoids.coprime _ hM
    rw [hsupport]
    exact h.avoids hu
  refine ⟨M, a, hM, h8, hsupport, ?_, ?_⟩
  · rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hc ha
  · intro d
    rw [show M.primeFactors = S from hsupport]
    exact ⟨fun h => ⟨hc h, (ha.iff_localClass d).mp h⟩, fun h => (ha.iff_localClass d).mpr h.2⟩

/-- The exact class for natural parameters, including the untwisted
parameter 1 when it satisfies the prescription. -/
theorem exact_class (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (u : ℕ → ℕ) (hu : ∀ p ∈ S, (u p).Coprime p) :
    ∃ (M : ℕ) (a : ℤ), M ≠ 0 ∧ 8 ∣ M ∧ M.primeFactors = S ∧ IsCoprime a (M : ℤ) ∧
      ∀ n : ℕ, Prescribed S u n ↔ n.Coprime M ∧ localClass M.primeFactors a n := by
  obtain ⟨M, a, hM, h8, hsupport, ha, h⟩ := exact_class_signed S h2 hS u hu
  refine ⟨M, a, hM, h8, hsupport, ha, fun n => ?_⟩
  simpa only [Int.natAbs_natCast] using h n

#print axioms Prescribed.avoids
#print axioms Prescribed.iff_localClass
#print axioms exact_modulus
#print axioms exact_class_signed
#print axioms exact_class

end PrimeTwists.Seed
