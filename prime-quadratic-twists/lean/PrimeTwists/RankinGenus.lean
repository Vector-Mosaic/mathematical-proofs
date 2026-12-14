module

public import Mathlib.Data.Nat.Factorization.Induction
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
public import PrimeTwists.TwistCoefficientsLocal

@[expose] public section

/-!
# Ideal counts in the genus Rankin series

The norm sign uses the other character at a prime dividing the first
discriminant factor. The resulting weighted ideal count has local coefficients
equal to the convolution of the two quadratic characters, including at two
and at ramified primes.
-/

noncomputable section

namespace PrimeTwists.Rankin

open TauCeti TauCeti.Multiquadratic

/-- At each prime use the first factor unless the prime divides it. -/
def normSign (D d : ℤ) (n : ℕ) : ℤ :=
  n.factorization.prod fun p e =>
    (if (p : ℤ) ∣ D then kroneckerSym d p else kroneckerSym D p) ^ e

theorem normSign_prime_pow (D d : ℤ) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    normSign D d (p ^ k) =
      (if (p : ℤ) ∣ D then kroneckerSym d p else kroneckerSym D p) ^ k := by
  rw [normSign, hp.factorization_pow]
  apply Finsupp.prod_single_index
  exact pow_zero _

theorem normSign_mul (D d : ℤ) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    normSign D d (n * m) = normSign D d n * normSign D d m := by
  unfold normSign
  rw [Nat.factorization_mul hn hm]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem normSign_one (D d : ℤ) : normSign D d 1 = 1 := by simp [normSign]

/-- Away from the first discriminant, the sign is its Kronecker character. -/
theorem normSign_of_coprime (D d : ℤ) {n : ℕ} (hn : n ≠ 0) (hc : n.Coprime D.natAbs) :
    normSign D d n = kroneckerSym D n := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => simp [normSign_one]
  | prime_mul p n hp ih =>
    obtain ⟨hpD, hnD⟩ := Nat.coprime_mul_iff_left.mp hc
    have hn' := right_ne_zero_of_mul hn
    have h : ¬ (p : ℤ) ∣ D := Int.natCast_dvd.not.mpr (hp.coprime_iff_not_dvd.mp hpD)
    have hsign : normSign D d p = kroneckerSym D p := by
      simpa [h] using normSign_prime_pow D d p hp 1
    rw [normSign_mul D d hp.ne_zero hn', hsign, ih hn' hnD, Nat.cast_mul,
      kroneckerSym_mul_right D (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hn')]

/-- Number of integral ideals of norm n, weighted by the sign at that norm. -/
def genusNumber (K : Type) [Field K] [NumberField K] (D d : ℤ) (n : ℕ) : ℤ :=
  normSign D d n * (dedekindZetaCoeff K n : ℤ)

variable (K : Type) [Field K] [NumberField K]

private theorem ideal_count_multiplicative :
    (normCoeff K (1 : IdealArithmeticFunction K)).IsMultiplicative :=
  IdealArithmeticFunction.isMultiplicative_one.normCoeff

theorem genusNumber_one (D d : ℤ) : genusNumber K D d 1 = 1 := by
  have h := (ideal_count_multiplicative K).map_one
  rw [normCoeff_one_apply, ite_eq_right one_ne_zero] at h
  rw [genusNumber, normSign_one, one_mul]
  exact_mod_cast h

/-- Multiplicativity at coprime positive indices follows by grouping integral ideals
according to their absolute norms. -/
theorem genusNumber_mul (D d : ℤ) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (hc : n.Coprime m) :
    genusNumber K D d (n * m) = genusNumber K D d n * genusNumber K D d m := by
  have h := (ideal_count_multiplicative K).map_mul_of_coprime hc
  simp only [normCoeff_one_apply, mul_ne_zero hn hm, hn, hm, ite_false] at h
  have hz : (dedekindZetaCoeff K (n * m) : ℤ) =
      (dedekindZetaCoeff K n : ℤ) * dedekindZetaCoeff K m := by exact_mod_cast h
  rw [genusNumber, normSign_mul D d hn hm, hz, genusNumber, genusNumber]
  ring

private theorem ideal_count_prime_pow (hK : Module.finrank ℚ K = 2)
    (D d : ℤ) (hΔ : NumberField.discr K = D * d) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (dedekindZetaCoeff K (p ^ k) : ℤ) =
      ∑ i ∈ Finset.range (k + 1), (kroneckerSym D p * kroneckerSym d p) ^ i := by
  rw [TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors hK (pow_ne_zero k hp.ne_zero),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, map_pow, ← Int.cast_natCast p, fundamentalDiscriminantChar_intCast,
    hΔ, kroneckerSym_mul_left_of_ne_neg_one (by omega : (p : ℤ) ≠ -1)]

/-- With x a unit of order dividing two, reflection of the summation index
moves the power of x to the first factor. -/
private theorem reflected_sum (x y : ℤ) (hx : x ^ 2 = 1) (k : ℕ) :
    x ^ k * (∑ i ∈ Finset.range (k + 1), (x * y) ^ i) =
      ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i) := by
  rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun i => x ^ i * y ^ (k - i)) (k + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he : x ^ k = x ^ (k - i) * x ^ i := by rw [← pow_add, Nat.sub_add_cancel hi']
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hi', he, mul_pow]
  calc
    _ = x ^ (k - i) * (x ^ 2) ^ i * y ^ i := by rw [← pow_mul, mul_comm 2, pow_mul]; ring
    _ = _ := by rw [hx, one_pow, mul_one]

/-- The local genus coefficient is the Dirichlet convolution of the two characters.
No separate condition on the prime or the two discriminant factors is required. -/
theorem genusNumber_prime_pow (hK : Module.finrank ℚ K = 2)
    (D d : ℤ) (hΔ : NumberField.discr K = D * d) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    genusNumber K D d (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), kroneckerSym D p ^ i * kroneckerSym d p ^ (k - i) := by
  rw [genusNumber, normSign_prime_pow D d p hp, ideal_count_prime_pow K hK D d hΔ p hp]
  by_cases h : (p : ℤ) ∣ D
  · rw [ite_eq_left h, (TwistCoefficients.symbol_zero_iff hp D).mpr h, zero_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with _ | i <;> simp
  rw [ite_eq_right h]
  apply reflected_sum
  have hx := (TwistCoefficients.symbol_zero_iff hp D).not.mpr h
  rcases (kroneckerSym_trichotomy D p).resolve_left hx with h | h <;> norm_num [h]

#print axioms normSign_prime_pow
#print axioms normSign_mul
#print axioms normSign_of_coprime
#print axioms genusNumber_one
#print axioms genusNumber_mul
#print axioms genusNumber_prime_pow

end PrimeTwists.Rankin

end
