module

public import Mathlib

@[expose] public section

/-!
# Local coefficients in the genus Rankin identity

Let a k be the coefficient at the k-th power of a prime. Pairing the
two twists gives a convolution. After subtracting the coefficient of
the genus series, the two endpoints vanish and the interior is the
same convolution shifted by two powers. The identities are integral
and allow either character value or the recurrence parameter to vanish.
-/

namespace PrimeTwists.Rankin

def pair (a : ℕ → ℤ) (x y : ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), (x ^ i * a i) * (y ^ (k - i) * a (k - i))

def genus (x y : ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), x ^ i * y ^ (k - i)

theorem genus_zero (x y : ℤ) : genus x y 0 = 1 := by simp [genus]

theorem genus_one (x y : ℤ) : genus x y 1 = x + y := by
  simp [genus, Finset.sum_range_succ, add_comm]

theorem pair_zero (a : ℕ → ℤ) (x y : ℤ) (h0 : a 0 = 1) :
    pair a x y 0 = 1 := by simp [pair, h0]

theorem pair_one (a : ℕ → ℤ) (x y : ℤ) (h0 : a 0 = 1) :
    pair a x y 1 = a 1 * genus x y 1 := by
  rw [genus_one]
  simp [pair, Finset.sum_range_succ, h0]
  ring

/-- Transfer one prime factor from the first index to the second. -/
theorem hecke_product (a : ℕ → ℤ) (z : ℤ) (h0 : a 0 = 1)
    (hr : ∀ k, a (k + 2) = a 1 * a (k + 1) - z * a k) (i j : ℕ) :
    a (i + 1) * a (j + 1) = a (i + j + 2) + z * a i * a j := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add j, hr j, h0]
    ring
  | succ i ih =>
    have h := ih (j + 1)
    rw [hr j] at h
    rw [hr i, show i.succ + j + 2 = i + (j + 1) + 2 by omega]
    linear_combination h

/-- The full prime-power recurrence, without any good-prime restrictions. -/
theorem pair_rec (a : ℕ → ℤ) (x y z : ℤ) (h0 : a 0 = 1)
    (hr : ∀ k, a (k + 2) = a 1 * a (k + 1) - z * a k) (k : ℕ) :
    pair a x y (k + 2) = a (k + 2) * genus x y (k + 2) + z * x * y * pair a x y k := by
  let F (i : ℕ) :=
    (x ^ i * a i) * (y ^ (k + 2 - i) * a (k + 2 - i)) -
      a (k + 2) * (x ^ i * y ^ (k + 2 - i))
  have hfirst : F 0 = 0 := by simp [F, h0, mul_comm]
  have hlast : F (k + 2) = 0 := by simp [F, h0, mul_comm]
  rw [← sub_eq_iff_eq_add']
  unfold pair genus
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  change ∑ i ∈ Finset.range (k + 2 + 1), F i = _
  rw [Finset.sum_range_succ, hlast, add_zero, Finset.sum_range_succ', hfirst,
    add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h := hecke_product a z h0 hr i (k - i)
  rw [show i + (k - i) + 2 = k + 2 by omega] at h
  dsimp only [F]
  rw [show k + 2 - (i + 1) = k - i + 1 by omega, pow_succ, pow_succ]
  linear_combination (x ^ i * x * (y ^ (k - i) * y)) * h

#print axioms pair_zero
#print axioms pair_one
#print axioms hecke_product
#print axioms pair_rec

end PrimeTwists.Rankin
