import PrimeTwists

/-!
# Prime-power coefficients of the elliptic Euler product

For a family indexed by distinct rational primes, every other local factor acts as
the identity on the selected prime powers. The stabilized finite products therefore
recover exactly the coefficients of the selected reciprocal series.
-/

noncomputable section
namespace PrimeTwists.Canonical

open scoped NumberField WeierstrassCurve
open ArithmeticFunction Filter IsDedekindDomain WeierstrassCurve TwistCoefficients

attribute [local instance 2000] HeightOneSpectrum.instAlgebraAdicCompletion

private theorem mul_other_prime_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (F : PowerSeries ℤ) (hf : F.constantCoeff = 1) (B : ArithmeticFunction ℤ) (k : ℕ) :
    (ofPowerSeries q F * B) (p ^ k) = B (p ^ k) := by
  conv_rhs => rw [← one_mul B]
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h1 : a.1 = 1
  · simp [h1, hf]
  have hd : a.1 ∣ p ^ k :=
    (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal ha)).1
  have ht : ¬∃ i : ℕ, q ^ i = a.1 := by
    rintro ⟨i, hi⟩
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact h1 hi.symm
    rw [← hi] at hd
    have hd' := dvd_trans (dvd_pow_self q hi0) hd
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd'))
  rw [ofPowerSeries_apply hq.one_lt, Function.extend_apply' _ _ _ ht, Pi.zero_apply,
    one_apply_ne h1]

private theorem prime_power_coeff {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq : ∀ i, (q i).Prime) (hi : Function.Injective q)
    (F : ι → PowerSeries ℤ) (hf : ∀ i, (F i).constantCoeff = 1) (v : ι) (k : ℕ) :
    eulerProduct (fun i => ofPowerSeries (q i) (F i)) (q v ^ k) =
      PowerSeries.coeff k (F v) := by
  classical
  obtain ⟨s, hs, hv⟩ := ((tendsTo_eulerProduct_ofPowerSeries q F hf (q v ^ k)).and
    (eventually_ge_atTop ({v} : Finset ι))).exists
  have hv' : v ∈ s := Finset.singleton_subset_iff.mp hv
  rw [← hs, ← Finset.prod_erase_mul _ _ hv']
  suffices ∀ t : Finset ι, v ∉ t →
      ((∏ i ∈ t, ofPowerSeries (q i) (F i)) * ofPowerSeries (q v) (F v)) (q v ^ k) =
        PowerSeries.coeff k (F v) from this _ (Finset.notMem_erase _ _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, one_mul, ofPowerSeries_apply_pow (hq v).one_lt]
  | @insert i t hit ih =>
    intro hn
    rw [Finset.mem_insert, not_or] at hn
    rw [Finset.prod_insert hit, mul_assoc,
      mul_other_prime_factor (hq v) (hq i) (hi.ne (Ne.symm hn.1)) _ (hf i), ih hn.2]

/-- At the prime below a rational place, the global Dirichlet coefficient is the
corresponding coefficient of that place's reciprocal Euler polynomial. -/
theorem curve_power (E : ShortCurve) (v : HeightOneSpectrum (𝓞 ℚ)) (k : ℕ) :
    E.model.LFunction (Ideal.absNorm v.asIdeal ^ k) =
      PowerSeries.coeff k ((E.model⁄(v.adicCompletion ℚ)).localPowerSeries
        (v.adicCompletionIntegers ℚ)) := by
  simp only [LFunction, localEulerFactor, residue_card]
  exact prime_power_coeff (fun w : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm w.asIdeal)
    prime_norm Rat.HeightOneSpectrum.absNorm_asIdeal_injective _
    (fun _ => constantCoeff_localPowerSeries _ _) v k

#print axioms curve_power

end PrimeTwists.Canonical
