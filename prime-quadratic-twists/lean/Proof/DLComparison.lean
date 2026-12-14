import DLSeries

/-!
# Local comparison by the first two terms

For r = 1/p the tails from exponent two onwards are O(r²), uniformly
for real t > 0. At primes away from the modulus the first-order loss
is precisely the term supplied by the zeta series. The remaining
multiplicative loss is bounded by 1 + 1024r².
-/

noncomputable section
namespace PrimeTwists.Moment.Lower

/-- Both families of prime-power bounds give the same geometric majorant. -/
theorem polynomial_le (k : ℕ) : ((k : ℝ)+1)^2 ≤ 4^k := by
  have h : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  calc
    _ ≤ ((2 : ℝ)^k)^2 := pow_le_pow_left₀ (by positivity) h 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

theorem square_prime_bound (E : ShortCurve) {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : square E t (p^k) ≤ ((k : ℝ)+1)^2 * (1 / (p : ℝ))^k := by
  calc
    _ ≤ (((k : ℝ)+1) * (Real.sqrt p)^k)^2 * weight t (p^k) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (prime_bound E p hp k) 2)
        (weight_nonneg _ _)
    _ = ((k : ℝ)+1)^2 * (zetaTerm t p)^k := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity),
        weight_pow, ← weight_scale t hp, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zeta_nonneg _ _) (zeta_le ht hp) k) (sq_nonneg _)

theorem square_first_bound (E : ShortCurve) {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) :
    square E t p ≤ 4 * (1 / (p : ℝ)) := by
  have h := square_prime_bound E ht hp 1
  norm_num at h ⊢
  exact h

theorem square_geometric (E : ShortCurve) {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : ‖square E t (p^k)‖ ≤ 5 * (4 * (1/(p:ℝ)))^k := by
  rw [Real.norm_of_nonneg (square_nonneg _ _ _), mul_pow, ← mul_assoc]
  refine (square_prime_bound E ht hp k).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (polynomial_le k).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem tail_bound {G : Type} [NormedAddCommGroup G] [CompleteSpace G] {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 10000) {f : ℕ → G}
    (h : ∀ k : ℕ, ‖f k‖ ≤ 5 * (4*r)^k) : ‖∑' k : ℕ, f (k+1+1)‖ ≤ 160*r^2 := by
  have hgeo := summable_geometric_of_lt_one (show 0 ≤ 4*r by positivity)
    (show 4*r < 1 by linarith)
  have hs := hgeo.mul_left (5*(4*r)^2)
  have h' (i : ℕ) : ‖f (i+1+1)‖ ≤ 5*(4*r)^2 * (4*r)^i := by
    refine (h _).trans_eq ?_
    rw [show i+1+1 = i+2 by rfl, pow_add]
    ring
  calc
    _ ≤ ∑' i : ℕ, ‖f (i+1+1)‖ :=
      norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h' hs)
    _ ≤ ∑' i : ℕ, 5*(4*r)^2 * (4*r)^i :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h' hs).tsum_le_tsum h' hs
    _ = 5*(4*r)^2 * (1-4*r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    _ ≤ 5*(4*r)^2 * 2 := mul_le_mul_of_nonneg_left
      (by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith) (by positivity)
    _ = _ := by ring

theorem small_reciprocal {p : ℕ} (hp : 10000 < p) : 1 / (p : ℝ) ≤ 1 / 10000 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact_mod_cast hp.le

theorem square_local_upper (E : ShortCurve) {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime)
    (hbig : 10000 < p) :
    (∑' k : ℕ, square E t (p^k)) ≤ 1 + square E t p + 160 * (1/(p:ℝ))^2 := by
  have hs := local_summable (square_summable E ht) hp
  have htail := tail_bound (by positivity) (small_reciprocal hbig) (square_geometric E ht hp)
  rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add, pow_zero,
    show square E t 1 = 1 by simp [square, weight, E.model.isMultiplicative_LFunction.map_one],
    pow_one, ← add_assoc]
  exact add_le_add le_rfl ((le_abs_self _).trans htail)

/-- The two factors 1-r and 1-B can reduce the first-order term c
by at most 8r². Here y is the first term of the local zeta series. -/
theorem first_lower {r c y B : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 10000)
    (hc : 0 ≤ c) (hc' : c ≤ 4*r) (hy : 0 ≤ y) (hB : B ≤ r) :
    c - y - 8*r^2 ≤ (1-r)*(c-y-B*c) := by
  have h₁ := mul_le_mul_of_nonneg_right hB hc
  have h₂ := mul_le_mul_of_nonneg_left hc' hr
  have h₃ := mul_nonneg hr hy
  have h₄ := mul_nonneg (show 0 ≤ 1-r by linarith) (sub_nonneg.mpr h₁)
  have h₅ := mul_nonneg (sq_nonneg r) hc
  linarith only [h₂, h₃, h₄, h₅]

theorem compare_large {r c y C D Z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 10000)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (hy' : y ≤ r)
    (hC : C ≤ 1 + c + 160*r^2) (hD : 1 + c - y - 168*r^2 ≤ D)
    (hZ : 1 + y ≤ Z) : C ≤ (1 + 1024*r^2) * Z * D := by
  have hd : 1 - 2*r ≤ D := by
    linarith only [hD, hc, hy', hr, mul_le_mul_of_nonneg_right hr' hr]
  have hd' : 1/2 ≤ D := by linarith
  have hz : 1 ≤ Z := by linarith
  have hyD : y - 2*r^2 ≤ y*D := by
    linarith only [mul_le_mul_of_nonneg_left hd hy, mul_le_mul_of_nonneg_left hy' hr]
  have hrD := mul_le_mul_of_nonneg_left hd' (sq_nonneg r)
  calc
    C ≤ (1 + y + 1024*r^2) * D := by linarith only [hC, hD, hyD, hrD, sq_nonneg r]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      linarith only [hZ, mul_le_mul_of_nonneg_left hz (sq_nonneg r)]

/-- One uniform bound for all the finitely many excluded Euler factors. -/
def omittedBound : ℝ := ∑' k : ℕ, ((k : ℝ)+1)^2 * (1/2 : ℝ)^k

theorem omitted_nonneg : 0 ≤ omittedBound := tsum_nonneg (fun _ => by positivity)

private theorem omitted_summable :
    Summable (fun k : ℕ => ((k : ℝ)+1)^2 * (1/2 : ℝ)^k) := by
  have h : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 h
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left (2:ℝ)
  have h₀ := summable_geometric_of_norm_lt_one h
  apply ((h₂.add h₁).add h₀).congr
  intro k
  ring

theorem square_omitted (E : ShortCurve) {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, square E t (p^k)) ≤ omittedBound := by
  apply (local_summable (square_summable E ht) hp).tsum_le_tsum _ omitted_summable
  intro k
  refine (square_prime_bound E ht hp k).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact pow_le_pow_left₀ (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)) _

#print axioms compare_large
#print axioms square_omitted

end PrimeTwists.Moment.Lower
