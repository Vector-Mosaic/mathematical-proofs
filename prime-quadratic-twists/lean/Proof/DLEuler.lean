import DLTerm

/-!
# A uniform comparison of Euler products

We allow all factors at primes of M by enlarging one constant in the
convergent product of 1 + K/p². The constant does not depend on t.
-/

noncomputable section
namespace PrimeTwists.Moment.Lower

open Filter Topology

theorem term_local_lower (E : ShortCurve) {M : ℕ} (hN : conductor E ∣ M)
    {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : p.Prime) (hM : ¬ p ∣ M) (hbig : 10000 < p) :
    1 + square E t p - zetaTerm t p - 168*(1/(p:ℝ))^2 ≤
      ‖∑' k : ℕ, term E M t (p^k)‖ := by
  have hr := small_reciprocal hbig
  have hf := first_lower (by positivity) hr (square_nonneg E t p) (square_first_bound E ht hp)
    (zeta_nonneg t p) (correction_le hp ht)
  have hs := local_summable (term_summable E M ht) hp
  have htail := tail_bound (by positivity) hr (term_geometric E ht hp hM)
  have hn := Complex.re_le_norm (-(∑' k : ℕ, term E M t (p^(k+1+1))))
  rw [Complex.neg_re, norm_neg] at hn
  apply le_trans _ (Complex.re_le_norm _)
  rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add,
    pow_zero, term_one, pow_one, Complex.add_re, Complex.add_re, Complex.one_re,
    term_first E hN hp hM]
  linarith only [hf, hn, htail]

def loss (M : ℕ) : ℝ := 1024 + (M:ℝ)^2 * omittedBound

def factor (M : ℕ) (p : Nat.Primes) : ℝ := 1 + loss M * (1 / (p.val:ℝ))^2

theorem loss_lower (M : ℕ) : 1024 ≤ loss M :=
  le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) omitted_nonneg)

theorem factor_lower (M : ℕ) (p : Nat.Primes) :
    1 + 1024 * (1/(p.val:ℝ))^2 ≤ factor M p :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right (loss_lower M) (sq_nonneg _))

theorem factor_nonneg (M : ℕ) (p : Nat.Primes) : 0 ≤ factor M p :=
  le_trans (by positivity) (factor_lower M p)

theorem omitted_le_factor (M : ℕ) [NeZero M] (p : Nat.Primes) (hp : p.val ∣ M) :
    omittedBound ≤ factor M p := by
  have hp₀ : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hm : (p.val : ℝ) ≤ M := by
    exact_mod_cast Nat.le_of_dvd (NeZero.pos M) hp
  calc
    _ = ((p.val : ℝ)^2 * omittedBound) * (1/(p.val:ℝ))^2 := by field_simp
    _ ≤ loss M * (1/(p.val:ℝ))^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp₀.le hm 2) omitted_nonneg)
        (le_add_of_nonneg_left (by norm_num))
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

theorem factor_product (M : ℕ) : Multipliable (factor M) := by
  have h : Summable (fun p : Nat.Primes => 1 / (p.val:ℝ)^2) :=
    (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective
      (i := fun p : Nat.Primes => p.val) Subtype.val_injective
  apply Real.multipliable_one_add_of_summable
  apply (h.mul_left (loss M)).congr
  intro p
  rw [div_pow, one_pow]

theorem local_compare (E : ShortCurve) (M : ℕ) [NeZero M] (hN : conductor E ∣ M)
    (hbig : ∀ p : ℕ, p.Prime → p ≤ 10000 → p ∣ M) {t : ℝ} (ht : 0 < t) (p : Nat.Primes) :
    (∑' k : ℕ, square E t (p.val^k)) ≤ factor M p *
      (∑' k : ℕ, zetaTerm t (p.val^k)) * ‖∑' k : ℕ, term E M t (p.val^k)‖ := by
  have hz := zeta_local_lower ht p.property
  have hz' := le_trans (le_add_of_nonneg_right (zeta_nonneg _ _)) hz
  by_cases hm : p.val ∣ M
  · rw [term_omitted E p.property hm, mul_one]
    exact (square_omitted E ht p.property).trans ((omitted_le_factor M p hm).trans
      (le_mul_of_one_le_right (factor_nonneg M p) hz'))
  · have hp : 10000 < p.val := lt_of_not_ge (fun h => hm (hbig p.val p.property h))
    have hc := compare_large (by positivity) (small_reciprocal hp) (square_nonneg E t p.val)
      (zeta_nonneg t p.val) (zeta_le ht p.property) (square_local_upper E ht p.property hp)
      (term_local_lower E hN ht p.property hm hp) hz
    exact hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (factor_lower M p) (zero_le_one.trans hz')) (norm_nonneg _))

theorem global_compare (E : ShortCurve) (M : ℕ) [NeZero M] (hN : conductor E ∣ M)
    (hbig : ∀ p : ℕ, p.Prime → p ≤ 10000 → p ∣ M) {t : ℝ} (ht : 0 < t) :
    (∑' n, square E t n) ≤ (∏' p, factor M p) * (∑' n, zetaTerm t n) *
      ‖∑' n, term E M t n‖ := by
  have hu := ((factor_product M).hasProd.mul (zeta_product ht)).mul (term_product E M ht)
  apply le_of_tendsto_of_tendsto' (square_product E ht) hu
  intro s
  exact Finset.prod_le_prod₀ (fun _ _ => tsum_nonneg (fun _ => square_nonneg _ _ _))
    (fun p _ => local_compare E M hN hbig ht p)

theorem product_nonneg (M : ℕ) : 0 ≤ ∏' p, factor M p := by
  apply ge_of_tendsto' (factor_product M).hasProd
  exact fun _ => Finset.prod_nonneg fun p _ => factor_nonneg M p

#print axioms term_local_lower
#print axioms global_compare

end PrimeTwists.Moment.Lower
