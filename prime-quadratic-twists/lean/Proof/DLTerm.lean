import DLComparison
import DAAnalytic

/-!
# Euler factors of the modified square sum

Removing the constant totient factor of the modulus gives an exactly
multiplicative series. We compare the norm of each local sum by bounding
the real part of the contribution at the first power of the prime.
-/

noncomputable section
namespace PrimeTwists.Moment.Lower

open scoped Classical

def term (E : ShortCurve) (M : ℕ) (t : ℝ) (r : ℕ) : ℂ :=
  if r.Coprime M then modified E t (r^2) * (weight t r : ℂ) * totFactor r else 0

theorem term_one (E : ShortCurve) (M : ℕ) (t : ℝ) : term E M t 1 = 1 := by
  simp [term, weight]

theorem term_zero (E : ShortCurve) (M : ℕ) (t : ℝ) : term E M t 0 = 0 := by
  simp [term]

theorem term_mul (E : ShortCurve) (M : ℕ) (t : ℝ) {m n : ℕ} (hc : m.Coprime n) :
    term E M t (m*n) = term E M t m * term E M t n := by
  have hwt : weight t (m*n) = weight t m * weight t n := by
    simp only [weight, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  simp only [term, Nat.coprime_mul_iff_left, mul_pow, modified_mul E t ((hc.pow_left 2).pow_right 2),
    hwt, Complex.ofReal_mul, tot_mul hc]
  by_cases hm : m.Coprime M
  · by_cases hn : n.Coprime M
    · rw [ite_eq_left ⟨hm, hn⟩, ite_eq_left hm, ite_eq_left hn]
      ring
    · simp [hn]
  · simp [hm]

theorem term_summable (E : ShortCurve) (M : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (term E M t) := by
  apply Summable.of_norm_bounded (summable_diagonal_norm E (t := t) ht)
  intro r
  unfold term
  split
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _),
      weight, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, Complex.ofReal_re]
    exact mul_le_of_le_one_right (by positivity) (tot_bound r)
  · rw [norm_zero]
    positivity

theorem term_product (E : ShortCurve) (M : ℕ) {t : ℝ} (ht : 0 < t) :
    HasProd (fun p : Nat.Primes => ‖∑' k : ℕ, term E M t (p.val^k)‖) ‖∑' n, term E M t n‖ :=
  (EulerProduct.eulerProduct_hasProd (term_one E M t) (term_mul E M t)
    (term_summable E M ht).norm (term_zero E M t)).norm

theorem diagonal_factor (E : ShortCurve) (M : ℕ) (t : ℝ) :
    diagonalSum E M t = totFactor M * ∑' n, term E M t n := by
  rw [diagonalSum, ← tsum_mul_left]
  apply tsum_congr
  intro r
  by_cases hr : r = 0
  · simp [hr, term_zero]
  by_cases hc : r.Coprime M
  · have hwt : (weight t r : ℂ) = (r:ℂ)^(-(2+2*(t:ℂ)) : ℂ) := by
      rw [weight, Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast
      rfl
    rw [ite_eq_left ⟨hc, hr⟩, term, ite_eq_left hc, hwt, tot_mul hc.symm]
    ring
  · simp [hc, term]

theorem term_omitted (E : ShortCurve) {M p : ℕ} (hp : p.Prime) (hM : p ∣ M) (t : ℝ) :
    ‖∑' k : ℕ, term E M t (p^k)‖ = 1 := by
  have hz (k : ℕ) (hk : k ≠ 0) : term E M t (p^k) = 0 := by
    have h : ¬ (p^k).Coprime M := by
      intro hc
      exact hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (dvd_pow_self p hk)) hM
    exact ite_eq_right h
  rw [tsum_eq_single 0 hz, pow_zero, term_one, norm_one]

theorem term_geometric (E : ShortCurve) {M p : ℕ} {t : ℝ} (ht : 0 < t)
    (hp : p.Prime) (hM : ¬ p ∣ M) (k : ℕ) :
    ‖term E M t (p^k)‖ ≤ 5 * (4 * (1/(p:ℝ)))^k := by
  have hc := hp.coprime_iff_not_dvd.mpr hM
  have ht' : -(1/8) ≤ (t:ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hk : ((k * 2 : ℕ) : ℝ) + 1 ≤ (4:ℝ)^k := by
    push_cast
    exact le_trans (by nlinarith [sq_nonneg (k : ℝ)]) (polynomial_le k)
  rw [term, ite_eq_left (hc.pow_left k), ← pow_mul, modified_prime_pow E t hp, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
  calc
    _ ≤ ‖localTerm E p t (k*2)‖ * weight t (p^k) :=
      mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (weight_nonneg _ _)) (tot_bound _)
    _ ≤ 5 * (((k*2:ℕ):ℝ) + 1) * (Real.sqrt p)^(k*2) * weight t (p^k) :=
      mul_le_mul_of_nonneg_right (localTerm_bound E hp ht' _) (weight_nonneg _ _)
    _ = 5 * (((k*2:ℕ):ℝ) + 1) * (zetaTerm t p)^k := by
      rw [Nat.mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity), weight_pow,
        ← weight_scale t hp, mul_pow, mul_assoc (5 * _)]
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hk (by norm_num))
        (pow_le_pow_left₀ (zeta_nonneg _ _) (zeta_le ht hp) _)
        (pow_nonneg (zeta_nonneg _ _) _) (by positivity)

def correction (p : ℕ) (t : ℝ) : ℝ := (1 + (p:ℝ)^(2 + 2*t : ℝ))⁻¹

theorem correction_le {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    correction p t ≤ 1 / (p : ℝ) := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  rw [correction, ← one_div]
  apply one_div_le_one_div_of_le (by linarith)
  have h := Real.rpow_le_rpow_of_exponent_le hp₁ (show 1 ≤ 2+2*t by linarith)
  rw [Real.rpow_one] at h
  linarith

private theorem correction_cast (p : ℕ) (t : ℝ) :
    (correction p t : ℂ) = adjust p t := by
  rw [correction, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  rfl

private theorem coeff_second (E : ShortCurve) {p : ℕ} (hp : p.Prime)
    (hN : ¬ p ∣ conductor E) :
    coeffE E (p^2) = (coeffE E p)^2 - p := by
  have h := Canonical.curve_recurrence E p hp 0
  simp only [ite_eq_right hN, Nat.zero_add, pow_one, pow_zero,
    E.model.isMultiplicative_LFunction.map_one, mul_one] at h
  rw [coeffE, h, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sq]
  rfl

/-- The first term beyond the constant, with its sign and exact correction. -/
theorem term_first (E : ShortCurve) {M p : ℕ} (hN : conductor E ∣ M)
    (hp : p.Prime) (hM : ¬ p ∣ M) (t : ℝ) :
    (term E M t p).re = (1-1/(p:ℝ)) *
      (square E t p - zetaTerm t p - correction p t * square E t p) := by
  have hN' : ¬ p ∣ conductor E := fun h => hM (dvd_trans h hN)
  have htot : totFactor p = 1-1/(p:ℂ) := by simpa using tot_prime_pow hp 0
  have hsq : ((square E t p : ℝ) : ℂ) = (coeffE E p)^2 * (weight t p : ℂ) := by
    rw [square, Complex.norm_intCast, sq_abs]
    push_cast
    rfl
  have heq : term E M t p = ↑((1-1/(p:ℝ)) *
      (square E t p - zetaTerm t p - correction p t * square E t p)) := by
    rw [term, ite_eq_left (hp.coprime_iff_not_dvd.mpr hM), modified_prime_pow E t hp,
      show localTerm E p t 2 = coeffE E (p^2) - adjust p t * coeffE E p * coeffE E p by
        simp [localTerm], coeff_second E hp hN', htot, ← weight_scale t hp]
    push_cast
    rw [hsq, correction_cast]
    ring
  rw [heq, Complex.ofReal_re]

#print axioms diagonal_factor
#print axioms term_product
#print axioms term_first

end PrimeTwists.Moment.Lower
