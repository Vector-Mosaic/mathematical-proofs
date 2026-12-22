import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# The prime-square tail with its logarithm

Chebyshev's elementary bound on the sum of log p gives a bound on each
dyadic shell. All estimates use finite sums, so the upper endpoint can
later be taken to infinity in any order allowed by the sieve.
-/

noncomputable section
open Finset Real
namespace TwoMarked.Corollary

theorem theta_cut {Y : ℕ} (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ p ≤ Y) :
    ∑ p ∈ S, log p ≤ log 4 * Y := by
  have hs : S ⊆ (Ioc 0 Y).filter Nat.Prime := by
    intro p hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(h p hp).1.pos,(h p hp).2⟩,(h p hp).1⟩
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Y))
  rw [Chebyshev.theta,Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg hs
  intro p hp _
  exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.pos)

theorem shell (Y : ℕ) (hY : 1 ≤ Y) (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ Y < p ∧ p ≤ 2*Y) :
    ∑ p ∈ S, log p / (p:ℝ)^2 ≤ 2 * log 4 / Y := by
  have hy : 0 < (Y:ℝ) := by exact_mod_cast hY
  calc
    _ ≤ ∑ p ∈ S, log p / (Y:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpr,hlt,_⟩ := h p hp
      have hn : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hpr.pos)
      gcongr
    _ = (∑ p ∈ S, log p) / (Y:ℝ)^2 := (sum_div ..).symm
    _ ≤ (log 4 * ((2*Y:ℕ):ℝ)) / (Y:ℝ)^2 := div_le_div_of_nonneg_right
      (theta_cut S (fun p hp => ⟨(h p hp).1,(h p hp).2.2⟩)) (by positivity)
    _ = _ := by push_cast; field_simp

theorem log_square_bound (k : ℕ) (Y : ℕ) (hY : 1 ≤ Y) (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ Y < p ∧ p ≤ Y * 2^k) :
    ∑ p ∈ S, log p / (p:ℝ)^2 ≤ 4 * log 4 / Y := by
  induction k generalizing Y S with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      have hh := h p hp
      simp only [pow_zero,mul_one] at hh
      exact hh.2.1.not_ge hh.2.2
    rw [he,sum_empty]
    exact div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by norm_num))) (by positivity)
  | succ k ih =>
    have hs : ∀ p ∈ S.filter (fun p => p ≤ 2*Y), p.Prime ∧ Y < p ∧ p ≤ 2*Y := by
      intro p hp
      obtain ⟨hm,hle⟩ := mem_filter.mp hp
      exact ⟨(h p hm).1,(h p hm).2.1,hle⟩
    have hr : ∀ p ∈ S.filter (fun p => ¬p ≤ 2*Y), p.Prime ∧ 2*Y < p ∧ p ≤ 2*Y * 2^k := by
      intro p hp
      obtain ⟨hm,hle⟩ := mem_filter.mp hp
      exact ⟨(h p hm).1,lt_of_not_ge hle,(h p hm).2.2.trans_eq (by ring)⟩
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ 2*Y)]
    refine (add_le_add (shell Y hY _ hs) (ih (2*Y) (by omega) _ hr)).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem prime_tail {Y : ℕ} (hY : 1 < Y) (S : Finset ℕ)
    (h : ∀ p ∈ S, p.Prime ∧ Y < p) :
    ∑ p ∈ S, 1 / (p:ℝ)^2 ≤ 4 * log 4 / (Y * log Y) := by
  let k := S.sup id
  have h1 : 1 ≤ Y := hY.le
  have hy : 1 < (Y:ℝ) := by exact_mod_cast hY
  have hn : 0 < log Y := log_pos hy
  have hb (p : ℕ) (hp : p ∈ S) : p ≤ Y * 2^k := by
    have hp' : p ≤ k := le_sup (f := id) hp
    exact hp'.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ h1))
  rw [← div_div, le_div_iff₀ hn,sum_mul]
  refine le_trans ?_ (log_square_bound k Y h1 S (fun p hp =>
    ⟨(h p hp).1,(h p hp).2,hb p hp⟩))
  refine sum_le_sum fun p hp => ?_
  rw [one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
    (Nat.cast_le.mpr (h p hp).2.le)) (by positivity)

end TwoMarked.Corollary
