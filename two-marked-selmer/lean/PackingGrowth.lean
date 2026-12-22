import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform divisor losses

The small prime cutoff depends only on k and ε. Each large prime power pays
for itself, and every small prime contributes at most one constant. -/

noncomputable section
namespace TwoMarked.Packing
open Finset Filter

private lemma local_power (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ e : ℕ, ((e+1 : ℕ) : ℝ)^k ≤ D * ((2:ℝ)^ε)^e := by
  have hr : 1 < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually_lt_const one_pos)
  let D := max ((N : ℝ)^k) ((2:ℝ)^ε)
  refine ⟨D, hr.le.trans (le_max_right _ _), fun e => ?_⟩
  rcases le_total N (e+1) with h | h
  · have := (div_lt_one (by positivity)).mp (hN _ h)
    rw [pow_succ'] at this
    exact this.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · apply le_trans _ (le_mul_of_one_le_right (by unfold D; positivity) (one_le_pow₀ hr.le))
    exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr h) _).trans (le_max_left _ _)

theorem divisor_growth (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ)^k ≤ C * (n:ℝ)^ε := by
  obtain ⟨D,hD,hlocal⟩ := local_power k hε
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((2:ℝ)^k)))
  refine ⟨D^T, pow_pos (zero_lt_one.trans_le hD) T, fun n hn => ?_⟩
  let d (p : ℕ) : ℝ := if p < T then D else 1
  have hf (p : ℕ) (hp : p ∈ n.primeFactors) (e : ℕ) :
      ((e+1 : ℕ) : ℝ)^k ≤ d p * ((p:ℝ)^e)^ε := by
    rw [← Real.rpow_natCast_mul (by positivity), mul_comm (e : ℝ), Real.rpow_mul_natCast
      (by positivity)]
    unfold d
    split
    next h =>
      refine (hlocal e).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) ?_ hε.le) _) ?_)
      · exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      · exact zero_le_one.trans hD
    next h =>
      rw [one_mul]
      have hpow : ((e+1 : ℕ) : ℝ) ≤ (2 : ℝ)^e := by
        exact_mod_cast (show e+1 ≤ 2^e from Nat.lt_two_pow_self)
      refine (pow_le_pow_left₀ (by positivity) hpow k).trans ?_
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (hT p (le_of_not_gt h)) _
  have hd : ∏ p ∈ n.primeFactors, d p ≤ D^T := by
    unfold d
    rw [← prod_filter, prod_const]
    apply pow_le_pow_right₀ hD
    rw [← card_range T]
    exact card_le_card fun i hi => mem_range.mpr (by simpa using (mem_filter.mp hi).2)
  have he : ∏ p ∈ n.primeFactors, ((p:ℝ)^n.factorization p)^ε = (n:ℝ)^ε := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne', Nat.cast_prod, ← prod_pow]
  refine (prod_le_prod₀ (fun i _ => by positivity) (fun i hi => hf i hi (n.factorization i))).trans ?_
  rw [prod_mul_distrib, he]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

theorem two_pow_card_le {n : ℕ} (hn : 0 < n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne', ← prod_const]
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨hprime,hd,hne⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.add_le_add_right (hprime.factorization_pos_of_dvd hne hd) 1

end TwoMarked.Packing
