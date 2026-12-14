import MBasic

/-!
# Local corrections to the elliptic coefficients

On Re t ≥ −1/8 the correction has a denominator separated from zero.
The estimates below are uniform in this whole half-plane.
-/
noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

private theorem lower_power {p : ℕ} (hp : p.Prime) :
    2 ≤ (p : ℝ) ^ (7 / 4 : ℝ) := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := Real.rpow_le_rpow_of_exponent_le (x := p) (by linarith)
    (show (1 : ℝ) ≤ 7 / 4 by norm_num)
  rw [Real.rpow_one] at h
  exact hp₂.trans h

private theorem lower_base {p : ℕ} (hp : p.Prime) {t : ℂ} (ht : -(1/8) ≤ t.re) :
    (p : ℝ) ^ (7/4 : ℝ) / 2 ≤ ‖1 + (p : ℂ) ^ (2 + 2*t)‖ := by
  have h : (p : ℝ) ^ (7/4 : ℝ) ≤ ‖(p : ℂ) ^ (2 + 2*t)‖ := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le)
    norm_num [Complex.mul_re]
    linarith
  have h' := norm_sub_norm_le ((p : ℂ) ^ (2 + 2*t)) (-1)
  rw [sub_neg_eq_add, add_comm _ (1 : ℂ), norm_neg, norm_one] at h'
  linarith [lower_power hp]

theorem adjust_bound {p : ℕ} (hp : p.Prime) {t : ℂ} (ht : -(1/8) ≤ t.re) :
    ‖adjust p t‖ ≤ 2 * (p : ℝ) ^ (-(7/4) : ℝ) := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [adjust, norm_inv, Real.rpow_neg hp₀.le, ← div_eq_mul_inv]
  simpa only [one_div, inv_div] using one_div_le_one_div_of_le
    (a := (p : ℝ) ^ (7/4 : ℝ) / 2) (by positivity) (lower_base hp ht)

theorem analytic_adjust {p : ℕ} (hp : p.Prime) {t : ℂ} (ht : -(1/8) ≤ t.re) :
    AnalyticAt ℂ (adjust p) t := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h : AnalyticAt ℂ (fun z : ℂ => 1 + (p : ℂ) ^ (2 + 2*z)) t := by
    apply AnalyticAt.add analyticAt_const
    apply AnalyticAt.cpow analyticAt_const
    · fun_prop
    · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hp₀))
  exact h.inv (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (lower_base hp ht)))

theorem coeffE_mul (E : ShortCurve) {m n : ℕ} (hc : m.Coprime n) :
    coeffE E (m*n) = coeffE E m * coeffE E n := by
  simp only [coeffE, E.model.isMultiplicative_LFunction.map_mul_of_coprime hc, Int.cast_mul]

@[simp] theorem modified_zero (E : ShortCurve) (t : ℂ) : modified E t 0 = 0 := by
  simp [modified]

@[simp] theorem modified_one (E : ShortCurve) (t : ℂ) : modified E t 1 = 1 := by
  simp [modified]

theorem modified_prime_pow (E : ShortCurve) (t : ℂ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) : modified E t (p^k) = localTerm E p t k := by
  by_cases hk : k = 0
  · simp [hk, localTerm]
  rw [modified, ite_eq_right (pow_ne_zero k hp.ne_zero), Nat.primeFactors_prime_pow hk hp,
    Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

theorem modified_mul (E : ShortCurve) (t : ℂ) {m n : ℕ} (hc : m.Coprime n) :
    modified E t (m*n) = modified E t m * modified E t n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  have hd := hc.disjoint_primeFactors
  simp only [modified, ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn,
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

theorem analytic_localTerm (E : ShortCurve) {p : ℕ} (hp : p.Prime)
    {t : ℂ} (ht : -(1/8) ≤ t.re) (k : ℕ) :
    AnalyticAt ℂ (fun z => localTerm E p z k) t := by
  cases k with
  | zero => simp only [localTerm]; exact analyticAt_const
  | succ k =>
    simp only [localTerm]
    exact analyticAt_const.sub (((analytic_adjust hp ht).mul analyticAt_const).mul analyticAt_const)

theorem analytic_modified (E : ShortCurve) (n : ℕ) {t : ℂ} (ht : -(1/8) ≤ t.re) :
    AnalyticAt ℂ (fun x => modified E x n) t := by
  by_cases hn : n = 0
  · simp only [hn, modified_zero]; exact analyticAt_const
  simp only [modified, ite_eq_right hn]
  exact Finset.analyticAt_fun_prod (f := fun p z => localTerm E p z (n.factorization p))
    _ fun p hp => analytic_localTerm E (Nat.mem_primeFactors.mp hp).1 ht _

#print axioms adjust_bound
#print axioms analytic_adjust
#print axioms modified_mul
#print axioms analytic_modified

theorem localTerm_bound (E : ShortCurve) {p : ℕ} (hp : p.Prime) {t : ℂ}
    (ht : -(1/8) ≤ t.re) (k : ℕ) :
    ‖localTerm E p t k‖ ≤ 5 * ((k : ℝ) + 1) * (Real.sqrt p)^k := by
  have ha : ‖adjust p t‖ ≤ 1 := by
    rw [adjust, norm_inv]
    have h : 1 ≤ ‖1 + (p : ℂ) ^ (2 + 2*t)‖ := by
      linarith [lower_base hp ht, lower_power hp]
    exact inv_le_one_of_one_le₀ h
  have hp₁ : ‖coeffE E p‖ ≤ 2 * Real.sqrt p := by
    simpa [coeffE, one_add_one_eq_two] using prime_bound E p hp 1
  cases k with
  | zero => norm_num [localTerm]
  | succ k =>
    rw [localTerm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hf : ‖coeffE E (p^k)‖ ≤ ((k : ℝ)+1) * (Real.sqrt p)^k := prime_bound E p hp k
    refine (add_le_add (prime_bound E p hp (k+1)) (mul_le_mul
      (mul_le_mul ha hp₁ (norm_nonneg _) zero_le_one) hf (norm_nonneg _) (by positivity))).trans ?_
    rw [Nat.cast_succ, pow_succ]
    have h : (0 : ℝ) ≤ (Real.sqrt p)^k * Real.sqrt p := by positivity
    nlinarith only [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h]

#print axioms localTerm_bound

/-- For large primes the power p^(ε k) absorbs the entire loss 5(k+1).
For each smaller prime we lose one fixed multiplier, independently of k. -/
private theorem local_loss {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ (p : ℕ), p.Prime → ∀ (k : ℕ), k ≠ 0 →
      5 * ((k : ℝ) + 1) ≤ (if p < N then C else 1) * ((p : ℝ)^ε)^k := by
  obtain ⟨N,hn⟩ := exists_nat_gt ((10 : ℝ) ^ ε⁻¹)
  let d := (2 : ℝ)^ε - 1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  let C := 5 * (1 + d⁻¹)
  have hC : 5 ≤ C := le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_right (by positivity))
  have hc : 5 ≤ C * d := by
    unfold C
    rw [mul_assoc, add_mul, one_mul, inv_mul_cancel₀ hd.ne']
    exact le_mul_of_one_le_right (by norm_num) (le_add_of_nonneg_left hd.le)
  refine ⟨N, C, by linarith, fun p hp k hk => ?_⟩
  split
  next =>
    have h₂ : 1 + d ≤ (p : ℝ)^ε := by
      unfold d
      rw [add_sub_cancel]
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) hε.le
    calc
      _ ≤ C + (k : ℝ) * (C * d) := by
        nlinarith only [hC, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k)]
      _ = C * (1 + (k : ℝ) * d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((one_add_mul_le_pow (by linarith : -2 ≤ d) k).trans
        (pow_le_pow_left₀ (by positivity) h₂ k)) (by linarith)
  next h =>
    have h' : 10 ≤ (p : ℝ)^ε := by
      have hm := Real.rpow_le_rpow (by positivity)
        (hn.le.trans (show (N : ℝ) ≤ p by exact_mod_cast le_of_not_gt h)) hε.le
      rwa [Real.rpow_inv_rpow (by norm_num) hε.ne'] at hm
    rw [one_mul]
    calc
      _ ≤ (5 : ℝ)^k * (2 : ℝ)^k :=
        mul_le_mul (le_self_pow₀ (by norm_num) hk)
          (by exact_mod_cast Nat.lt_two_pow_self (n := k)) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← mul_pow, show (5 : ℝ) * 2 = 10 by norm_num]
        exact pow_le_pow_left₀ (by norm_num) h' k

/-- Uniformity in the curve and the whole closed half-plane. -/
theorem modified_uniform_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ShortCurve) (t : ℂ), -(1/8) ≤ t.re → ∀ n : ℕ,
      ‖modified E t n‖ ≤ C * (n : ℝ) ^ (1/2 + ε : ℝ) := by
  obtain ⟨N,C,hC,h⟩ := local_loss hε
  have hCp : 0 < C := by linarith
  refine ⟨C^N, by positivity, fun E t ht n => ?_⟩
  by_cases hn : n = 0
  · rw [hn, modified_zero, norm_zero]
    positivity
  have hcount : (n.primeFactors.filter (· < N)).card ≤ N := by
    refine le_trans (Finset.card_le_card (t := Finset.range N) ?_) (Finset.card_range N).le
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  let g (p : ℕ) := (p : ℝ)^(n.factorization p)
  have hg : (∏ p ∈ n.primeFactors, g p) = (n : ℝ) := by
    have hf := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at hf
    dsimp only [g]
    exact_mod_cast hf
  let f (p : ℕ) := if p < N then C else 1
  have hf : (∏ p ∈ n.primeFactors, f p) ≤ C ^ N := by
    unfold f
    rw [← Finset.prod_filter (fun p => p < N) (fun _ => C), Finset.prod_const]
    exact pow_le_pow_right₀ hC hcount
  rw [modified, ite_eq_right hn, norm_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, f p * g p ^ (1/2 + ε : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      have hprime := (Nat.mem_primeFactors.mp hp).1
      have hp₀ : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hk : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]
        exact hp)
      unfold g
      rw [← Real.rpow_natCast_mul hp₀.le, mul_comm (n.factorization p : ℝ),
        Real.rpow_mul_natCast hp₀.le, add_comm (1/2 : ℝ), Real.rpow_add hp₀, mul_pow,
        ← Real.sqrt_eq_rpow, ← mul_assoc]
      exact (localTerm_bound E hprime ht _).trans
        (mul_le_mul_of_nonneg_right (h p hprime _ hk) (by positivity))
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ g (fun p _ => by unfold g; positivity), hg]
      exact mul_le_mul_of_nonneg_right hf (by positivity)

theorem modified_bound (E : ShortCurve) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℂ), -(1/8) ≤ t.re → ∀ n : ℕ,
      ‖modified E t n‖ ≤ C * (n : ℝ) ^ (1/2 + ε : ℝ) := by
  obtain ⟨C,hC,h⟩ := modified_uniform_bound hε
  exact ⟨C,hC,h E⟩

#print axioms modified_uniform_bound
#print axioms modified_bound

end PrimeTwists.Moment
