import MCConvolve

/-!
# A summable bound for the squarefree correction

In the three nonconstant degrees distribute p between u and v so
n = u v². After the local loss at small primes, the resulting bound
is a constant times (uv)^(-9/8). The pair (u,v) recovers n.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

variable (E : ShortCurve) {p : ℕ} {t : ℂ}

private theorem local_bounds (hp : p.Prime) (ht : -(1/8) ≤ t.re) :
    ‖cLocal E t p 1‖ ≤ 21 * (p : ℝ)^(0:ℝ) ∧
    ‖cLocal E t p 2‖ ≤ 21 * (p : ℝ)^(1:ℝ) ∧
    ‖cLocal E t p 3‖ ≤ 21 * (p : ℝ)^(3/2:ℝ) := by
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have ha : ‖coeffE E p‖ ≤ 2 * Real.sqrt p := by
    simpa [coeffE, one_add_one_eq_two] using prime_bound E p hp 1
  have hm : ‖modified E t p‖ ≤ 10 * Real.sqrt p := by
    have h := modified_prime_pow E t hp 1
    rw [pow_one] at h
    rw [h]
    simpa only [Nat.cast_one, one_add_one_eq_two, pow_one, show (5:ℝ)*2 = 10 by norm_num]
      using localTerm_bound E hp ht 1
  have hq : ‖quadratic E p‖ ≤ (p:ℝ) := by
    rw [quadratic]
    split <;> simp
  refine ⟨?_,?_,?_⟩
  · rw [cLocal_one E t hp, norm_neg, norm_mul]
    apply (mul_le_mul (adjust_bound hp ht) ha (norm_nonneg _) (by positivity)).trans
    rw [Real.sqrt_eq_rpow, mul_mul_mul_comm, ← Real.rpow_add hp₀]
    exact mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num))
      (by positivity) (by norm_num)
  · rw [cLocal, Real.rpow_one]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add hq (mul_le_mul hm ha (norm_nonneg _) (by positivity))).trans ?_
    rw [mul_mul_mul_comm (10:ℝ), ← sq, Real.sq_sqrt hp₀.le]
    linarith
  · rw [cLocal, norm_mul]
    refine (mul_le_mul hm hq (norm_nonneg _) (by positivity)).trans ?_
    rw [show (3/2:ℝ) = 1/2 + 1 by norm_num, Real.rpow_add hp₀, Real.rpow_one,
      ← Real.sqrt_eq_rpow, mul_assoc]
    gcongr
    norm_num

private def loss (T n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, if p < T then (21:ℝ) else 1

private theorem loss_nonneg (T n : ℕ) : 0 ≤ loss T n :=
  Finset.prod_nonneg fun _ _ => by split <;> norm_num

private theorem loss_bound (T n : ℕ) : loss T n ≤ (21:ℝ)^T := by
  have hcount : (n.primeFactors.filter (· < T)).card ≤ T := by
    refine le_trans (Finset.card_le_card (t := Finset.range T) ?_) (Finset.card_range T).le
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  rw [loss, ← Finset.prod_filter (fun p => p < T) (fun _ => (21:ℝ)), Finset.prod_const]
  exact pow_le_pow_right₀ (by norm_num) hcount

variable {T : ℕ} (hT : 21 ≤ (T:ℝ)^(1/8:ℝ))

include hT in
private theorem weighted_at_prime (hp : p.Prime) (k l : ℕ) (hk : k ≠ 0)
    {a : ℝ} (ha : a + 1/8 ≤ (k:ℝ)*(11/8) + l*(-9/8))
    (hc : ‖cLocal E t p k‖ ≤ 21 * (p:ℝ)^a) :
    ‖c E t (p^k)‖ / (↑(p^k) : ℝ)^(11/8:ℝ) ≤
      loss T (p^k) * (↑(p^l) : ℝ)^(-9/8:ℝ) := by
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hl : 21 ≤ loss T (p^k) * (p:ℝ)^(1/8:ℝ) := by
    rw [loss, Nat.primeFactors_prime_pow hk hp, Finset.prod_singleton]
    split
    · exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hp₁ (by norm_num))
    · rw [one_mul]
      exact hT.trans (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (by omega : T ≤ p)) (by norm_num))
  rw [c_prime_pow E t hp, Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast_mul hp₀.le,
    ← Real.rpow_natCast_mul hp₀.le, div_le_iff₀ (by positivity)]
  refine (hc.trans (mul_le_mul_of_nonneg_right hl (by positivity))).trans ?_
  rw [mul_assoc, mul_assoc, ← Real.rpow_add hp₀, ← Real.rpow_add hp₀]
  apply mul_le_mul_of_nonneg_left _ (loss_nonneg _ _)
  exact Real.rpow_le_rpow_of_exponent_le hp₁ (by linarith)

include hT in
private theorem split_bound (n : ℕ) :
    ∃ u v : ℕ, n = u*v^2 ∧ ∀ t : ℂ, -(1/8) ≤ t.re →
      ‖c E t n‖ / (n:ℝ)^(11/8:ℝ) ≤ loss T n * (↑(u*v) : ℝ)^(-9/8:ℝ) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero =>
    refine ⟨0,1,by simp,fun t _ => ?_⟩
    rw [c_zero, norm_zero, zero_div]
    exact mul_nonneg (loss_nonneg _ _) (by positivity)
  | prime_pow p k hp =>
    match k with
    | 0 =>
      refine ⟨1,1,by simp,fun _ _ => ?_⟩
      simp [loss]
    | 1 =>
      refine ⟨p,1,by ring,fun t ht => ?_⟩
      rw [mul_one]
      simpa only [pow_one] using weighted_at_prime E hT hp 1 1 (by decide)
        (a := 0) (by norm_num) (local_bounds E hp ht).1
    | 2 =>
      refine ⟨1,p,by ring,fun t ht => ?_⟩
      rw [one_mul]
      simpa only [pow_one] using weighted_at_prime E hT hp 2 1 (by decide)
        (a := 1) (by norm_num) (local_bounds E hp ht).2.1
    | 3 =>
      refine ⟨p,p,by ring,fun t ht => ?_⟩
      rw [← sq]
      exact weighted_at_prime E hT hp 3 2 (by decide)
        (a := 3/2) (by norm_num) (local_bounds E hp ht).2.2
    | j+4 =>
      refine ⟨p^(j+4),1,by simp,fun t _ => ?_⟩
      rw [c_prime_pow E t hp, cLocal, norm_zero, zero_div]
      exact mul_nonneg (loss_nonneg _ _) (by positivity)
  | coprime a b ha hb h ia ib =>
    obtain ⟨u,v,hu,h₁⟩ := ia
    obtain ⟨r,s,hr,h₂⟩ := ib
    refine ⟨u*r,v*s,by rw [hu,hr]; ring,fun t ht => ?_⟩
    have hl : loss T (a*b) = loss T a * loss T b := by
      rw [loss, loss, loss, Nat.primeFactors_mul (by omega) (by omega),
        Finset.prod_union h.disjoint_primeFactors]
    rw [c_mul E t h, norm_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      ← div_mul_div_comm, hl, show u*r*(v*s) = (u*v)*(r*s) by ring,
      Nat.cast_mul (u*v), Real.mul_rpow (by positivity) (by positivity),
      mul_mul_mul_comm (loss T a)]
    exact mul_le_mul (h₁ t ht) (h₂ t ht) (by positivity)
      (mul_nonneg (loss_nonneg _ _) (by positivity))

/-- One summable sequence works throughout the closed half-plane. -/
theorem c_majorant :
    ∃ h : ℕ → ℝ, Summable h ∧ ∀ t : ℂ, -(1/8) ≤ t.re → ∀ n : ℕ,
      ‖c E t n‖ / (n:ℝ)^(11/8:ℝ) ≤ h n := by
  obtain ⟨T,hT⟩ := exists_nat_gt ((21:ℝ)^((1/8:ℝ)⁻¹))
  have ht : 21 ≤ (T:ℝ)^(1/8:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hT.le (by norm_num : (0:ℝ) ≤ 1/8)
    rwa [Real.rpow_inv_rpow (by norm_num) (by norm_num)] at h
  choose u v hu hv using split_bound E ht
  let w : ℕ → ℝ := fun n => (n:ℝ)^(-9/8:ℝ)
  have hw : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  have hw₀ : 0 ≤ w := fun n => by change 0 ≤ (n:ℝ)^(-9/8:ℝ); positivity
  have hin : Function.Injective (fun n => (u n, v n)) := by
    intro m n h
    rw [hu m, hu n, show u m = u n from congrArg Prod.fst h, show v m = v n from congrArg Prod.snd h]
  refine ⟨fun n => (21:ℝ)^T * (w (u n) * w (v n)),
    ((hw.mul_of_nonneg hw hw₀ hw₀).comp_injective hin).mul_left _, ?_⟩
  intro t ht n
  apply (hv n t ht).trans
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right (loss_bound T n) (by positivity)

#print axioms c_majorant

end PrimeTwists.Moment
