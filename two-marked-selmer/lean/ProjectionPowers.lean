import TransferenceHeight
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.PSeries

/-!
# Summing the intermediate range without dyadic endpoints

We reserve a factor p^(-1.0001) from the power saving. Its sum over
all positive integers is finite. This yields a uniform estimate for
the entire band without floor errors at either end.
-/
noncomputable section
namespace TwoMarked.Projection
open Finset

variable {N p : ℕ} {H P t C τ ε : ℝ}

theorem root_le_size (N : ℕ) : (Nat.nthRoot 12 N:ℝ) ≤ Flags.size N := by
  have h : 0 ≤ Flags.size N := by unfold Flags.size; positivity
  apply le_of_pow_le_pow_left₀ (by decide : (12:ℕ) ≠ 0) h
  rw [Flags.size, ← Real.rpow_mul_natCast (by positivity),
    show ((1:ℝ)/12)*↑(12:ℕ) = 1 by norm_num, Real.rpow_one]
  exact_mod_cast Nat.pow_nthRoot_le (a := N) (n := 12) (Or.inl (by decide))

theorem band (h : N^1499 < p^12000) (k : p^50 ≤ N^9) :
    (Flags.size N)^(1.499:ℝ) ≤ p ∧ (p:ℝ) ≤ (Flags.size N)^(2.16:ℝ) := by
  have h₀ : 0 ≤ Flags.size N := by unfold Flags.size; positivity
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (12000:ℕ) ≠ 0) (by positivity)
    rw [Flags.size, ← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast (by positivity),
      show (1:ℝ)/12*1.499*↑(12000:ℕ) = ↑(1499:ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast h.le
  · apply le_of_pow_le_pow_left₀ (by decide : (50:ℕ) ≠ 0) (by positivity)
    rw [Flags.size, ← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast (by positivity),
      show (1:ℝ)/12*2.16*↑(50:ℕ) = ↑(9:ℕ) by norm_num, Real.rpow_natCast]
    exact_mod_cast k

theorem slope (hh : 1 < H) (hp : 0 < P) (hl : H^(1.499:ℝ) ≤ P) (hu : P ≤ H^(2.16:ℝ)) :
    ∃ t : ℝ, 1.499 ≤ t ∧ t ≤ 2.16 ∧ P = H^t := by
  have he := Real.rpow_logb (zero_lt_one.trans hh) hh.ne' hp
  refine ⟨Real.logb H P, ?_, ?_, he.symm⟩ <;>
    rw [← Real.rpow_le_rpow_left_iff hh, he]
  · exact hl
  · exact hu

theorem exponents (hl : 1.499 ≤ t) (hu : t ≤ 2.16) (hτ : 0 ≤ τ) :
    9 + 72*τ - 2*t + ε + (12-2*t)*0.0551 ≤
        (8-0.0028399+72*τ+ε) + t*(-1.0001) ∧
    t*2.5 + ε + (12-2*t)*0.0551 ≤
        (8-0.0028399+72*τ+ε) + t*(-1.0001) := by
  constructor <;> linarith

theorem radius_power (hh : 0 < H) (C τ : ℝ) :
    (8*(C * H^((1:ℝ)/2+4*τ))^2)^9 = (8*C^2)^9 * H^((9:ℝ)+72*τ) := by
  rw [mul_pow C, ← mul_assoc, mul_pow, ← Real.rpow_mul_natCast hh.le,
    ← Real.rpow_mul_natCast hh.le, show ((1:ℝ)/2+4*τ)*↑(2:ℕ)*↑(9:ℕ) = 9+72*τ by ring]

theorem discriminant_power (hh : 0 < H) (t : ℝ) :
    (H^12 / (H^t)^2)^(0.0551:ℝ) = H^(((12:ℝ)-2*t)*0.0551) := by
  rw [← Real.rpow_natCast H 12, ← Real.rpow_mul_natCast hh.le,
    ← Real.rpow_sub hh, ← Real.rpow_mul hh.le]
  congr 1
  push_cast
  ring

theorem bound_power (hh : 1 < H) (hτ : 0 ≤ τ) (hp : 0 < P)
    (hl : H^(1.499:ℝ) ≤ P) (hu : P ≤ H^(2.16:ℝ)) :
    ((8*(C*H^((1:ℝ)/2+4*τ))^2)^9 / P^2 + P^(2.5:ℝ)) *
       (H^ε * (H^12 / P^2)^(0.0551:ℝ)) ≤
    ((8*C^2)^9 + 1) * H^(8-0.0028399+72*τ+ε) * P^(-1.0001:ℝ) := by
  obtain ⟨t,ht,ht',rfl⟩ := slope hh hp hl hu
  have h₀ := zero_lt_one.trans hh
  obtain ⟨h₁,h₂⟩ := exponents (ε := ε) ht ht' hτ
  have hA := Real.rpow_le_rpow_of_exponent_le hh.le h₁
  have hB := Real.rpow_le_rpow_of_exponent_le hh.le h₂
  rw [Real.rpow_add h₀, Real.rpow_add h₀,
    Real.rpow_add h₀ (8-0.0028399+72*τ+ε)] at hA hB
  have he : (H^t)^2 = H^((2:ℝ)*t) := by
    rw [← Real.rpow_mul_natCast h₀.le]
    push_cast
    rw [mul_comm t]
  rw [radius_power h₀, discriminant_power h₀, ← Real.rpow_mul h₀.le,
    ← Real.rpow_mul h₀.le, he, mul_div_assoc]
  have hU : H^((9:ℝ)+72*τ)/H^((2:ℝ)*t) = H^((9:ℝ)+72*τ-2*t) :=
    (Real.rpow_sub h₀ _ _).symm
  rw [hU]
  linear_combination (8*C^2)^9 * hA + hB

def summationCost := ∑' n : ℕ, (n:ℝ)^(-1.0001:ℝ)

theorem sum_bound (S : Finset ℕ) : ∑ n ∈ S, (n:ℝ)^(-1.0001:ℝ) ≤ summationCost := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : (-1.0001:ℝ) < -1)
  exact h.sum_le_tsum S (fun _ _ => by positivity)

end TwoMarked.Projection

