import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A bound on simultaneous divisibility

Two positive quantities divisible after scaling by the same modulus give
a cubic lower bound. Comparing this with a quadratic upper bound controls
the modulus independently of the two quantities.
-/

namespace PrimeTwists.Descent

theorem precision_bound (C D K B m r t k z : ℕ)
    (hm : 0 < m) (hC : 0 < C) (hD : 0 < D) (hK : 0 < K) (_hB : 0 < B)
    (hr : 0 < r) (ht : 0 < t) (hk : 0 < k) (hkC : k ≤ 2 * C) (hz : 0 < z)
    (hrd : m ∣ (D * k * z) * r) (htd : m ∣ (K * C) * t)
    (hsize : r ^ 2 * t ≤ (2 * B) * (2 * m) ^ 2) :
    m ≤ 8 * B * (D * (2 * C) * z) ^ 2 * (K * C) := by
  have hm₁ : m ≤ D * (2 * C) * z * r :=
    (Nat.le_of_dvd (by positivity) hrd).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkC)))
  have hm₂ : m ≤ K * C * t := Nat.le_of_dvd (by positivity) htd
  apply le_of_mul_le_mul_left _ (show 0 < m ^ 2 by positivity)
  calc
    m ^ 2 * m ≤ (D * (2 * C) * z * r) ^ 2 * (K * C * t) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hm₁ _) hm₂
    _ = (D * (2 * C) * z) ^ 2 * (K * C) * (r ^ 2 * t) := by ring
    _ ≤ (D * (2 * C) * z) ^ 2 * (K * C) * ((2 * B) * (2 * m) ^ 2) :=
      Nat.mul_le_mul_left _ hsize
    _ = m ^ 2 * (8 * B * (D * (2 * C) * z) ^ 2 * (K * C)) := by ring

#print axioms precision_bound

end PrimeTwists.Descent
