import TransferenceMedium

/-! # Relating the tensor parameter to the integer height cutoff -/

namespace TwoMarked.Flags
open Filter Topology Finset TwoMarked.Orbit
open scoped Classical

noncomputable def size (N : ℕ) : ℝ := (N : ℝ)^((1 : ℝ)/12)

theorem size_tends : Tendsto size atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp tendsto_natCast_atTop_atTop

theorem size_le (N : ℕ) (hN : 1 ≤ Nat.nthRoot 12 N) :
    size N ≤ 2 * (Nat.nthRoot 12 N : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : 12 ≠ (0:ℕ)) (by positivity)
  have ht : size N ^ 12 = (N : ℝ) := by
    rw [size, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [ht]
  exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 12 ≠ 0) N).le.trans
    (Nat.pow_le_pow_left (by omega : Nat.nthRoot 12 N + 1 ≤ 2 * Nat.nthRoot 12 N) 12)

def primes (N : ℕ) := (range (N+1)).filter (fun p =>
    p.Prime ∧ N < p^84 ∧ p^12000 ≤ N^1499)

private theorem exponent_order {N p a b : ℕ} (hp : 0 < p) (ha : a ≠ 0) (hab : a ≤ b)
    (h : p^b ≤ N^a) : p ≤ N := by
  by_contra! hn
  exact (Nat.pow_lt_pow_left hn ha).not_ge ((Nat.pow_le_pow_right hp hab).trans h)

theorem mem_primes {N p : ℕ} :
    p ∈ primes N ↔ p.Prime ∧ N < p^84 ∧ p^12000 ≤ N^1499 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_range.mpr ?_,h⟩⟩
  apply Nat.lt_succ_of_le
  exact exponent_order h.1.pos (by decide : (1499:ℕ) ≠ 0) (by decide : 1499 ≤ 12000) h.2.2

theorem primes_geometry (N : ℕ) (p : ℕ) (hp : p ∈ primes N) :
    size N ^ ((1:ℝ)/7) ≤ p ∧ (p : ℝ) ≤ size N ^ ((1499:ℝ)/1000) := by
  obtain ⟨_,hl,hu⟩ := mem_primes.mp hp
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (84:ℕ) ≠ 0) (by positivity)
    rw [size, ← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast (by positivity),
      show ((1:ℝ)/12*(1/7))*↑(84:ℕ) = 1 by norm_num, Real.rpow_one]
    exact_mod_cast hl.le
  · have h : 0 ≤ size N := by unfold size; positivity
    apply le_of_pow_le_pow_left₀ (by decide : (12000:ℕ) ≠ 0) (by positivity)
    rw [size, ← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast (by positivity),
      show ((1:ℝ)/12*(1499/1000))*↑(12000:ℕ) = ↑(1499:ℕ) by norm_num,
      Real.rpow_natCast]
    exact_mod_cast hu

end TwoMarked.Flags

