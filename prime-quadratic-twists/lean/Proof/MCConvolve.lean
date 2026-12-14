import MACoeff

/-!
# Recovering squarefree support by convolution

The local numerator is the polynomial 1 + Aₚ X. Multiplying by the
elliptic Euler denominator leaves at most four coefficients, including
the constant term. This accounts for the linear bad factors as well.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

variable (E : ShortCurve) (t : ℂ)

def quadratic (p : ℕ) : ℂ := if p ∣ conductor E then 0 else (p:ℂ)

/-- Coefficients of (1 + Aₚ X) times the local Euler denominator. -/
def cLocal (p : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => modified E t p - coeffE E p
  | 2 => quadratic E p - modified E t p * coeffE E p
  | 3 => modified E t p * quadratic E p
  | _ + 4 => 0

theorem cLocal_poly (p : ℕ) (X : ℂ) :
    cLocal E t p 0 + cLocal E t p 1 * X + cLocal E t p 2 * X^2 +
      cLocal E t p 3 * X^3 = (1 + modified E t p * X) * denom E p X := by
  simp only [cLocal, quadratic, denom]
  ring1

def c (n : ℕ) : ℂ := if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, cLocal E t p (n.factorization p)

@[simp] theorem c_zero : c E t 0 = 0 := by simp [c]
@[simp] theorem c_one : c E t 1 = 1 := by simp [c]

theorem c_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    c E t (p^k) = cLocal E t p k := by
  by_cases hk : k = 0
  · simp [hk, cLocal]
  rw [c, ite_eq_right (pow_ne_zero k hp.ne_zero), Nat.primeFactors_prime_pow hk hp,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

theorem c_mul {m n : ℕ} (hc : m.Coprime n) :
    c E t (m*n) = c E t m * c E t n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hd := hc.disjoint_primeFactors
  simp only [c, ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn,
    Nat.primeFactors_mul hm hn, Nat.factorization_mul hm hn, Finsupp.add_apply,
    Finset.prod_union hd]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hz : n.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun h => Finset.disjoint_left.mp hd hp
        (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h, hn⟩)
    rw [hz, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hz : m.factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun h => Finset.disjoint_left.mp hd.symm hp
        (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, h, hm⟩)
    rw [hz, zero_add]

private theorem analytic_cLocal (p k : ℕ) {u : ℂ} (hu : -(1/8) ≤ u.re) :
    AnalyticAt ℂ (fun z => cLocal E z p k) u := by
  have h := analytic_modified E p hu
  match k with
  | 0 => exact analyticAt_const
  | 1 => exact h.sub analyticAt_const
  | 2 => exact analyticAt_const.sub (h.mul analyticAt_const)
  | 3 => exact h.mul analyticAt_const
  | _+4 => exact analyticAt_const

theorem analytic_c (n : ℕ) {t : ℂ} (ht : -(1/8) ≤ t.re) :
    AnalyticAt ℂ (fun z => c E z n) t := by
  by_cases hn : n = 0
  · simp only [hn, c_zero]; exact analyticAt_const
  simp only [c, ite_eq_right hn]
  exact Finset.analyticAt_fun_prod (f := fun p z => cLocal E z p (n.factorization p))
    _ fun p _ => analytic_cLocal E p _ ht

theorem coeffE_one : coeffE E 1 = 1 := by
  simp [coeffE, E.model.isMultiplicative_LFunction.map_one]

theorem cLocal_one {p : ℕ} (hp : p.Prime) :
    cLocal E t p 1 = -(adjust p t * coeffE E p) := by
  have h := modified_prime_pow E t hp 1
  simp only [localTerm, Nat.zero_add, pow_one, pow_zero, coeffE_one, mul_one] at h
  rw [cLocal, h]
  ring1

private theorem recursion {p : ℕ} (hp : p.Prime) (k : ℕ) :
    coeffE E (p^(k+2)) = coeffE E p * coeffE E (p^(k+1)) -
      quadratic E p * coeffE E (p^k) := by
  simp only [coeffE, quadratic, Canonical.curve_recurrence E p hp k]
  push_cast
  split <;> simp

private theorem local_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (if Squarefree (p^k) then modified E t (p^k) else 0) =
      ∑ i ∈ Finset.range (k+1), cLocal E t p i * coeffE E (p^(k-i)) := by
  have hsq : Squarefree p := (Nat.prime_iff.mp hp).squarefree
  have hns (j : ℕ) : ¬ Squarefree (p^(j+2)) := by
    rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
    omega
  match k with
  | 0 => simp [cLocal, coeffE_one]
  | 1 =>
    simp [Finset.sum_range_succ, hsq, cLocal, coeffE_one]
  | 2 =>
    have hr := recursion E hp 0
    simp only [Nat.zero_add, pow_one, pow_zero, coeffE_one] at hr
    rw [ite_eq_right (hns 0)]
    simp [Finset.sum_range_succ, cLocal, coeffE_one]
    rw [hr]
    ring1
  | j+3 =>
    rw [ite_eq_right (hns (j+1)), Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [cLocal, zero_mul, Finset.sum_const_zero, zero_add, one_mul, Nat.sub_zero,
      show j+3-1 = j+2 by omega, show j+3-2 = j+1 by omega,
      show j+3-3 = j by omega]
    rw [recursion E hp (j+1), recursion E hp j]
    ring1

private theorem convolve_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (if Squarefree (p^k) then modified E t (p^k) else 0) =
      ∑ ab ∈ (p^k).divisorsAntidiagonal, c E t ab.1 * coeffE E ab.2 := by
  rw [Nat.sum_divisorsAntidiagonal (fun a b => c E t a * coeffE E b),
    Nat.divisors_prime_pow hp, Finset.sum_map, local_sum E t hp]
  refine Finset.sum_congr rfl fun i hi => ?_
  change _ = c E t (p^i) * coeffE E (p^k / p^i)
  rw [c_prime_pow E t hp, Nat.pow_div (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hp.pos]

/-- Coefficient identity over every integer, with no restriction on t. -/
theorem convolve (n : ℕ) :
    (if Squarefree n then modified E t n else 0) =
      ∑ ab ∈ n.divisorsAntidiagonal, c E t ab.1 * coeffE E ab.2 := by
  let C : ArithmeticFunction ℂ := ⟨c E t,c_zero E t⟩
  let A : ArithmeticFunction ℂ := ⟨coeffE E,by simp [coeffE]⟩
  have hc : C.IsMultiplicative := ⟨c_one E t,fun {_ _} h => c_mul E t h⟩
  have ha : A.IsMultiplicative := ⟨coeffE_one E,fun {_ _} h => coeffE_mul E h⟩
  change _ = (C*A) n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp => exact convolve_power E t hp k
  | coprime a b _ _ h h₁ h₂ =>
    rw [(hc.mul ha).map_mul_of_coprime h, ← h₁, ← h₂, modified_mul E t h]
    by_cases h₃ : Squarefree a <;> by_cases h₄ : Squarefree b <;> simp [Nat.squarefree_mul h, h₃, h₄]

#print axioms analytic_c
#print axioms convolve

end PrimeTwists.Moment
