import MEBase

/-!
# Reciprocals of elliptic Euler polynomials

At an absolutely summable argument the coefficient recurrence evaluates the
inverse Euler polynomial. The corrected terms alter only the numerator.
-/
noncomputable section
namespace PrimeTwists.Moment.Euler
open TauCeti
open scoped Classical

theorem coeff_zero (E : ShortCurve) : coeffE E 0 = 0 := by simp [coeffE]
theorem coeff_one (E : ShortCurve) : coeffE E 1 = 1 := by
  simp [coeffE, E.model.isMultiplicative_LFunction.map_one]

/-- A common absolute majorant for the two expansions. -/
theorem summable_weighted {a : ℕ → ℂ} {z : ℂ} (hz : 10 < z.re)
    {C : ℝ} (hc : ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ)^2) :
    Summable (fun n : ℕ => a n * (n : ℂ)^(-(1+z))) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (1-z.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply Summable.of_norm_bounded (h.mul_left C)
  intro n
  by_cases hn : n = 0
  · subst n
    have ha := hc 0
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at ha
    rw [norm_eq_zero.mp (le_antisymm ha (norm_nonneg _)), zero_mul, norm_zero, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  refine (mul_le_mul_of_nonneg_right (hc n) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_natCast _ 2, ← Real.rpow_add hp]
  congr 2
  norm_num
  ring

theorem summable_coeff (E : ShortCurve) {z : ℂ} (hz : 10 < z.re) (χ : ℕ → ℂ)
    (h : ∀ n, ‖χ n‖ ≤ 1) :
    Summable (fun n : ℕ => coeffE E n * χ n * (n : ℂ)^(-(1+z))) := by
  refine summable_weighted (a := fun n => coeffE E n * χ n) hz (C := 1) ?_
  intro n
  rw [norm_mul, one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h n)).trans (coarse E n)

theorem cpow_nat_pow (p k : ℕ) (s : ℂ) :
    ((p^k : ℕ) : ℂ)^s = ((p : ℂ)^s)^k := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

/-- Pass from any bounded multiplicative sign to one prime-power subseries. -/
theorem summable_local (E : ShortCurve) {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : 10 < z.re)
    (χ : ℕ → ℂ) (h : ∀ n, ‖χ n‖ ≤ 1) (hpow : ∀ k : ℕ, χ (p^k) = (χ p)^k) :
    Summable (fun k : ℕ => coeffE E (p^k) * (χ p * (p : ℂ)^(-(1+z)))^k) := by
  have ha := (summable_coeff E hz χ h).comp_injective (pow_right_strictMono₀ hp.one_lt).injective
  refine ha.congr fun k => ?_
  simp only [Function.comp_apply, hpow, cpow_nat_pow, mul_pow, mul_assoc]

private theorem denominator_identity {u : ℕ → ℂ} (hs : Summable u)
    {a b : ℂ} (h₀ : u 0 = 1) (h₁ : u 1 = a)
    (hr : ∀ k, u (k+2) = a * u (k+1) - b * u k) :
    (1 - a + b) * (∑' k, u k) = 1 := by
  have h₁' := (summable_nat_add_iff 1).mpr hs
  have ht : (∑' k, u (k+2)) = a * (∑' k, u (k+1)) - b * (∑' k, u k) := by
    simp_rw [hr]
    rw [(h₁'.mul_left a).tsum_sub (hs.mul_left b), tsum_mul_left, tsum_mul_left]
  have h₂ := h₁'.tsum_eq_zero_add
  have h₃ := hs.tsum_eq_zero_add
  change (∑' k, u (k+1)) = u 1 + ∑' k, u (k+2) at h₂
  rw [h₁, ht] at h₂
  rw [h₀] at h₃
  linear_combination (1 - a) * h₃ + h₂

theorem denom_mul (E : ShortCurve) {p : ℕ} (hp : p.Prime) {X : ℂ}
    (hs : Summable fun k : ℕ => coeffE E (p^k) * X^k) :
    denom E p X * (∑' k : ℕ, coeffE E (p^k) * X^k) = 1 := by
  apply denominator_identity hs
  · simp [coeff_one]
  · simp
  intro k
  have he : coeffE E (p^(k+2)) = coeffE E p * coeffE E (p^(k+1)) -
      (if p ∣ conductor E then 0 else (p : ℂ)) * coeffE E (p^k) := by
    unfold coeffE
    rw [Canonical.curve_recurrence E p hp k]
    split <;> push_cast <;> rfl
  rw [he, pow_add X k 2, pow_succ X k]
  ring

theorem localTerm_sum (E : ShortCurve) {p : ℕ} (hp : p.Prime) (t : ℂ) {X : ℂ}
    (hs : Summable fun k : ℕ => coeffE E (p^k) * X^k) :
    (∑' k : ℕ, localTerm E p t k * X^k) =
      (1 - adjust p t * coeffE E p * X) * (denom E p X)⁻¹ := by
  let c := adjust p t * coeffE E p * X
  let u (k : ℕ) := coeffE E (p^k) * X^k
  let v (k : ℕ) := localTerm E p t k * X^k
  have hv (k : ℕ) : v (k+1) = u (k+1) - c * u k := by
    simp only [v, localTerm, u, c, pow_succ X]
    ring
  have hs₁ : Summable (fun k => u (k+1)) := (summable_nat_add_iff 1).mpr hs
  have hs₂ : Summable (fun k => c * u k) := hs.mul_left c
  have hsv : Summable v := (summable_nat_add_iff 1).mp ((hs₁.sub hs₂).congr fun k => (hv k).symm)
  have hinv : (∑' k, u k) = (denom E p X)⁻¹ := eq_inv_of_mul_eq_one_right (denom_mul E hp hs)
  change (∑' k, v k) = (1-c) * _
  rw [← hinv, hsv.tsum_eq_zero_add]
  simp_rw [hv]
  rw [hs₁.tsum_sub hs₂, tsum_mul_left]
  have hz : v 0 = u 0 := by simp [v, u, localTerm, coeff_one]
  rw [hz]
  have he : (∑' k, u k) = u 0 + ∑' k, u (k+1) := hs.tsum_eq_zero_add
  linear_combination -he

#print axioms denom_mul
#print axioms localTerm_sum
end PrimeTwists.Moment.Euler
