module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# The square correction in the Rankin convolution

Extend the prescribed values on primes completely multiplicatively.
Placing this function at the square indices gives a multiplicative
arithmetic function. Its Dirichlet convolution has a two-step
prime-power recurrence for every input arithmetic function.
-/

namespace PrimeTwists.Rankin

open ArithmeticFunction

/-- The completely multiplicative extension of the prime values of c,
with value zero at zero. -/
noncomputable def primeExtension (c : ℕ → ℤ) : ℕ →*₀ ℤ where
  toFun n := if n = 0 then 0 else n.factorization.prod (fun p k => c p ^ k)
  map_zero' := ite_eq_left rfl
  map_one' := by simp
  map_mul' := by
    intro m n
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn,
      Nat.factorization_mul hm hn, Finsupp.prod_add_index' (fun _ => pow_zero _)
        (fun _ _ _ => pow_add _ _ _)]

theorem primeExtension_apply (c : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    primeExtension c n = n.factorization.prod (fun p k => c p ^ k) :=
  ite_eq_right hn

theorem primeExtension_prime (c : ℕ → ℤ) (p : ℕ) (hp : p.Prime) :
    primeExtension c p = c p := by
  rw [primeExtension_apply c hp.ne_zero, hp.factorization,
    Finsupp.prod_single_index (by simp), pow_one]

/-- At each prime the exponent must be even, and the local value
uses half the exponent. -/
noncomputable def squareCorr (c : ℕ → ℤ) : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else n.factorization.prod
    (fun p k => if Even k then c p ^ (k / 2) else 0)
  map_zero' := ite_eq_left rfl

theorem squareCorr_apply (c : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    squareCorr c n = n.factorization.prod (fun p k => if Even k then c p ^ (k / 2) else 0) :=
  ite_eq_right hn

theorem squareCorr_mult (c : ℕ → ℤ) : (squareCorr c).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [squareCorr_apply], ?_⟩
  intro m n hm hn hc
  rw [squareCorr_apply c (mul_ne_zero hm hn), squareCorr_apply c hm, squareCorr_apply c hn,
    Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index_of_disjoint hc.disjoint_primeFactors _

/-- Only square indices contribute. -/
theorem squareCorr_eq_zero_of_not_isSquare (c : ℕ → ℤ) {n : ℕ} (h : ¬IsSquare n) :
    squareCorr c n = 0 := by
  have hn : n ≠ 0 := by rintro rfl; exact h (by simp)
  rw [Nat.isSquare_iff_even_factorization] at h
  obtain ⟨p, h⟩ := not_forall.mp h
  obtain ⟨_, hp⟩ := not_imp.mp h
  rw [squareCorr_apply c hn, Finsupp.prod]
  refine Finset.prod_eq_zero (i := p) (Finsupp.mem_support_iff.mpr ?_) (ite_eq_right hp)
  intro h0
  exact hp (by simp [h0])

/-- The coefficient at a square is the completely multiplicative
extension evaluated at its nonnegative square root. -/
theorem squareCorr_sq (c : ℕ → ℤ) (m : ℕ) :
    squareCorr c (m ^ 2) = primeExtension c m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rw [squareCorr_apply c (pow_ne_zero 2 hm), primeExtension_apply c hm,
    Finsupp.prod, Finsupp.prod, Nat.support_factorization, Nat.support_factorization,
    Nat.primeFactors_pow _ (by decide : 2 ≠ 0)]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ite_eq_left (even_two.mul_right _),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- The nonzero indices are precisely the positive squares avoiding
all primes at which the specified local value vanishes. -/
theorem squareCorr_ne_zero_iff (c : ℕ → ℤ) (n : ℕ) :
    squareCorr c n ≠ 0 ↔ n ≠ 0 ∧ IsSquare n ∧
      ∀ p : ℕ, p.Prime → p ∣ n → c p ≠ 0 := by
  constructor
  · intro h
    have hn : n ≠ 0 := by rintro rfl; exact h ArithmeticFunction.map_zero
    have hs : IsSquare n := by
      by_contra hns
      exact h (squareCorr_eq_zero_of_not_isSquare c hns)
    refine ⟨hn, hs, ?_⟩
    intro p hp hpn hz
    have he := Nat.isSquare_iff_even_factorization.mp hs p hp
    have hk : n.factorization p / 2 ≠ 0 := by
      have hpos := hp.factorization_pos_of_dvd hn hpn
      rw [Nat.even_iff] at he
      omega
    apply h
    rw [squareCorr_apply c hn, Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩) ?_
    rw [ite_eq_left he, hz, zero_pow hk]
  · rintro ⟨hn, hs, hc⟩
    rw [squareCorr_apply c hn, Finsupp.prod, Nat.support_factorization]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    obtain ⟨hprime, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    rw [ite_eq_left (Nat.isSquare_iff_even_factorization.mp hs p hprime)]
    exact pow_ne_zero _ (hc p hprime hpn)

theorem squareCorr_prime_pow (c : ℕ → ℤ) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    squareCorr c (p ^ k) = if Even k then c p ^ (k / 2) else 0 := by
  rw [squareCorr_apply c (pow_ne_zero k hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (by simp)]

/-- The correction depends only on the prescribed values at primes. -/
theorem squareCorr_congr {c d : ℕ → ℤ} (h : ∀ p : ℕ, p.Prime → c p = d p) :
    squareCorr c = squareCorr d := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (squareCorr_mult c)
    _ (squareCorr_mult d)).mpr
  intro p k hp
  rw [squareCorr_prime_pow c p hp, squareCorr_prime_pow d p hp, h p hp]

theorem squareCorr_prime (c : ℕ → ℤ) (p : ℕ) (hp : p.Prime) : squareCorr c p = 0 := by
  simpa using squareCorr_prime_pow c p hp 1

theorem squareCorr_prime_pow_add_two (c : ℕ → ℤ) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    squareCorr c (p ^ (k + 2)) = c p * squareCorr c (p ^ k) := by
  rw [squareCorr_prime_pow c p hp, squareCorr_prime_pow c p hp]
  have he : Even (k + 2) ↔ Even k := by simp only [Nat.even_iff]; omega
  simp only [he, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ', mul_ite, mul_zero]

private theorem conv_prime_pow (f a : ArithmeticFunction ℤ) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (f * a) (p ^ k) = ∑ i ∈ Finset.range (k + 1), f (p ^ i) * a (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * a y),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp.pos]

/-- There is no square correction at degree one in a prime. -/
theorem squareCorr_one (c : ℕ → ℤ) (a : ArithmeticFunction ℤ) (p : ℕ) (hp : p.Prime) :
    (squareCorr c * a) p = a p := by
  simpa [Finset.sum_range_succ, squareCorr_prime c p hp, (squareCorr_mult c).map_one] using
    conv_prime_pow (squareCorr c) a p hp 1

/-- Splitting off exponents zero and one gives the two-step recurrence.
No multiplicativity hypothesis on the input function is needed. -/
theorem squareCorr_rec (c : ℕ → ℤ) (a : ArithmeticFunction ℤ) (p : ℕ) (hp : p.Prime)
    (k : ℕ) : (squareCorr c * a) (p ^ (k + 2)) =
      a (p ^ (k + 2)) + c p * (squareCorr c * a) (p ^ k) := by
  rw [conv_prime_pow _ _ _ hp, conv_prime_pow _ _ _ hp,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.zero_add, pow_zero, pow_one, (squareCorr_mult c).map_one,
    squareCorr_prime c p hp, zero_mul, one_mul, add_zero]
  rw [add_comm, Finset.mul_sum]
  apply congrArg (_ + ·)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [squareCorr_prime_pow_add_two c p hp, Nat.add_sub_add_right, mul_assoc]

#print axioms primeExtension
#print axioms primeExtension_apply
#print axioms primeExtension_prime
#print axioms squareCorr
#print axioms squareCorr_apply
#print axioms squareCorr_mult
#print axioms squareCorr_eq_zero_of_not_isSquare
#print axioms squareCorr_sq
#print axioms squareCorr_ne_zero_iff
#print axioms squareCorr_prime_pow
#print axioms squareCorr_congr
#print axioms squareCorr_prime
#print axioms squareCorr_prime_pow_add_two
#print axioms squareCorr_one
#print axioms squareCorr_rec

end PrimeTwists.Rankin
