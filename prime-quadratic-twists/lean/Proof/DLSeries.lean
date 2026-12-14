import MBasic

/-!
# Real Dirichlet series for the diagonal comparison

The square of the Fourier coefficient has an extra factor of the prime
in its first local term. The compensating series is ζ(1 + 2t). Only its
upper bound on the real line is needed.
-/

noncomputable section
namespace PrimeTwists.Moment.Lower

open Filter Topology

def weight (t : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-(2 + 2*t) : ℝ)

def square (E : ShortCurve) (t : ℝ) (n : ℕ) : ℝ :=
  ‖(E.model.LFunction n : ℂ)‖^2 * weight t n

def zetaTerm (t : ℝ) (n : ℕ) : ℝ := (n : ℝ)^(-(1 + 2*t) : ℝ)

theorem weight_nonneg (t : ℝ) (n : ℕ) : 0 ≤ weight t n := by
  unfold weight
  positivity

theorem square_nonneg (E : ShortCurve) (t : ℝ) (n : ℕ) : 0 ≤ square E t n :=
  mul_nonneg (sq_nonneg _) (weight_nonneg t n)

theorem zeta_nonneg (t : ℝ) (n : ℕ) : 0 ≤ zetaTerm t n := by
  unfold zetaTerm
  positivity

theorem weight_pow (t : ℝ) (p k : ℕ) : weight t (p^k) = weight t p ^ k := by
  unfold weight
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_comm (k : ℝ),
    Real.rpow_mul_natCast (by positivity)]

theorem weight_scale (t : ℝ) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) * weight t p = zetaTerm t p := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold zetaTerm weight
  rw [show -(1+2*t) = -(2+2*t) + 1 by ring, Real.rpow_add_one hp₀.ne', mul_comm]

theorem zeta_le {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) :
    zetaTerm t p ≤ 1 / (p : ℝ) := by
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  calc
    _ ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp₁ (by linarith)
    _ = _ := by rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div]

theorem square_summable (E : ShortCurve) {t : ℝ} (ht : 0 < t) :
    Summable (square E t) := by
  obtain ⟨C, hC, h⟩ := bound E (show 0 < t/2 by positivity)
  have hs := (Real.summable_nat_rpow.mpr (show -(1+t) < -1 by linarith)).mul_left (C^2)
  apply Summable.of_nonneg_of_le (square_nonneg E t) _ hs
  intro n
  by_cases hn : n = 0
  · simp [square, hn]
    positivity
  have hpos : (0 : ℝ) < n := by positivity
  calc
    _ ≤ (C * (n : ℝ) ^ (1/2 + t/2 : ℝ))^2 * weight t n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h n) 2) (weight_nonneg _ _)
    _ = _ := by
      unfold weight
      rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hpos.le, ← Real.rpow_add hpos]
      push_cast
      ring_nf

theorem zeta_summable {t : ℝ} (ht : 0 < t) : Summable (zetaTerm t) :=
  Real.summable_nat_rpow.mpr (by linarith)

theorem square_product (E : ShortCurve) {t : ℝ} (ht : 0 < t) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, square E t (p.val^k)) (∑' n, square E t n) := by
  apply EulerProduct.eulerProduct_hasProd (f := square E t)
  · simp [square, weight, E.model.isMultiplicative_LFunction.map_one]
  · intro m n h
    simp only [square, E.model.isMultiplicative_LFunction.map_mul_of_coprime h,
      Int.cast_mul, norm_mul, mul_pow, weight, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  · exact (square_summable E ht).norm
  · simp [square]

theorem zeta_product {t : ℝ} (ht : 0 < t) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, zetaTerm t (p.val^k)) (∑' n, zetaTerm t n) := by
  apply EulerProduct.eulerProduct_hasProd (f := zetaTerm t)
  · simp [zetaTerm]
  · intro m n _
    simp only [zetaTerm, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  · exact (zeta_summable ht).norm
  · rw [zetaTerm, Nat.cast_zero, Real.zero_rpow (show -(1 + 2*t) ≠ 0 by linarith)]

theorem local_summable {G : Type} [NormedAddCommGroup G] [CompleteSpace G]
    {f : ℕ → G} (hs : Summable f) {p : ℕ} (hp : p.Prime) :
    Summable (fun k : ℕ => f (p^k)) :=
  hs.comp_injective (pow_right_strictMono₀ hp.one_lt).injective

theorem zeta_local_lower {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) :
    1 + zetaTerm t p ≤ ∑' k : ℕ, zetaTerm t (p^k) := by
  have hs := local_summable (zeta_summable ht) hp
  simpa [zetaTerm, Finset.sum_range_succ] using hs.sum_le_tsum (Finset.range 2) (fun _ _ => zeta_nonneg _ _)

private theorem integral_bound {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∑ i ∈ Finset.range n, zetaTerm t (i+1+1) ≤ 1 / (2*t) := by
  let r := -(1+2*t)
  have h₀ : 0 < 2*t := by positivity
  have hanti : AntitoneOn (fun x : ℝ => x ^ r) (Set.Icc 1 (1 + n : ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (show r ≤ 0 by unfold r; linarith)).mono
      (fun x hx => lt_of_lt_of_le zero_lt_one hx.1)
  calc
    _ = ∑ i ∈ Finset.range n, (1 + ((i+1 : ℕ) : ℝ)) ^ r := by
      apply Finset.sum_congr rfl
      intro i _
      unfold zetaTerm r
      rw [Nat.cast_add, Nat.cast_one, add_comm _ (1 : ℝ)]
    _ ≤ ∫ x : ℝ in 1..1 + n, x ^ r := hanti.sum_le_integral
    _ ≤ _ := by
      have hn : (1 : ℝ) ≤ 1 + n := by simp
      rw [integral_rpow (.inr ⟨show r ≠ -1 by unfold r; linarith, by
        rw [Set.uIcc_of_le hn]
        simp⟩), Real.one_rpow, show r + 1 = -(2*t) by unfold r; ring, div_neg,
        ← neg_div, div_le_div_iff_of_pos_right h₀]
      linarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 1+n by positivity) (-(2*t))]

/-- Integral comparison after removing the terms at zero and one. -/
theorem zeta_upper {t : ℝ} (ht : 0 < t) :
    (∑' n, zetaTerm t n) ≤ 1 + 1/(2*t) := by
  have hs := zeta_summable ht
  have hs' := (summable_nat_add_iff 1).mpr hs
  rw [hs.tsum_eq_zero_add, hs'.tsum_eq_zero_add]
  have h₀ : zetaTerm t 0 = 0 := by
    rw [zetaTerm, Nat.cast_zero, Real.zero_rpow (show -(1 + 2*t) ≠ 0 by linarith)]
  have h₁ : zetaTerm t (0+1) = 1 := by simp [zetaTerm]
  rw [h₀, zero_add, h₁]
  exact add_le_add le_rfl (((summable_nat_add_iff 1).mpr hs').tsum_le_of_sum_range_le
    (integral_bound ht))

#print axioms square_product
#print axioms zeta_product
#print axioms zeta_upper

end PrimeTwists.Moment.Lower
