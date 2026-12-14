import MELocal
noncomputable section
namespace PrimeTwists.Moment
open TauCeti
open scoped Classical

namespace Euler

/-- A square factor in the twist excludes primes dividing its square root. -/
def nTerm (E : ShortCurve) (N b : ℕ) (z t : ℂ) (n : ℕ) : ℂ :=
  if n.Coprime N then modified E t n * (jacobiSym (b : ℤ) n : ℂ) * (n : ℂ)^(-(1+z))
  else 0

theorem nSum_eq (E : ShortCurve) (M b r : ℕ) (z t : ℂ) :
    nSum E M b r z t = ∑' n, nTerm E (M*r) b z t n := by
  unfold nSum
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn, nTerm]
  by_cases hm : n.Coprime M
  · rw [ite_eq_left ⟨hm, hn⟩, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.pow_left]
    by_cases hr : n.Coprime r
    · have hg : (r:ℤ).gcd n = 1 := (Int.gcd_natCast_natCast r n).trans hr.symm
      simp [nTerm, Nat.coprime_mul_iff_right, hm, hr, jacobiSym.sq_one hg]
    · have hj : jacobiSym (r:ℤ) n = 0 := by
        rw [jacobiSym.eq_zero_iff, Int.gcd_natCast_natCast]
        exact ⟨hn, fun h => hr (Nat.coprime_comm.mp h)⟩
      simp [nTerm, Nat.coprime_mul_iff_right, hr, hj]
  · simp [nTerm, Nat.coprime_mul_iff_right, hm]

theorem jacobi_norm (b n : ℕ) : ‖(jacobiSym (b:ℤ) n : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy b n with h | h | h <;> simp [h]

variable (E : ShortCurve) (N b : ℕ) (z t : ℂ)

theorem nTerm_one : nTerm E N b z t 1 = 1 := by
  simp [nTerm, jacobiSym.one_right]

theorem nTerm_zero : nTerm E N b z t 0 = 0 := by
  simp [nTerm]

theorem nTerm_mul {m n : ℕ} (h : m.Coprime n) :
    nTerm E N b z t (m*n) = nTerm E N b z t m * nTerm E N b z t n := by
  by_cases hm : m = 0
  · simp [hm, nTerm_zero]
  by_cases hn : n = 0
  · simp [hn, nTerm_zero]
  by_cases h₁ : m.Coprime N
  · by_cases h₂ : n.Coprime N
    · simp only [nTerm, Nat.coprime_mul_iff_left, ite_eq_left h₁, ite_eq_left h₂, ite_eq_left (And.intro h₁ h₂),
        modified_mul E t h, jacobiSym.mul_right' _ hm hn, Int.cast_mul, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow]
      ring
    · simp [nTerm, Nat.coprime_mul_iff_left, h₂]
  · simp [nTerm, Nat.coprime_mul_iff_left, h₁]

theorem nTerm_summable (hz : 10 < z.re) (ht : -(1/8) ≤ t.re) :
    Summable (nTerm E N b z t) := by
  obtain ⟨C, hC, h⟩ := modified_bound E (ε := 3/2) (by norm_num)
  let a (n : ℕ) : ℂ := if n.Coprime N then modified E t n * (jacobiSym (b : ℤ) n : ℂ) else 0
  have ha (n : ℕ) : ‖a n‖ ≤ C * (n:ℝ)^2 := by
    unfold a
    split
    · rw [norm_mul]
      have hh := h t ht n
      rw [show (1/2+3/2:ℝ) = 2 by norm_num, Real.rpow_two] at hh
      exact (mul_le_of_le_one_right (norm_nonneg _) (jacobi_norm b n)).trans hh
    · rw [norm_zero]
      positivity
  apply (summable_weighted hz ha).congr
  intro n
  simp only [nTerm, a, ite_mul, zero_mul]

theorem nTerm_prime_power (hz : 10 < z.re) {p : ℕ} (hp : p.Prime) :
    (∑' k : ℕ, nTerm E N b z t (p^k)) =
      if p ∣ N then 1 else numerator E b p z t * (twistDenom E b p z)⁻¹ := by
  by_cases hd : p ∣ N
  · rw [ite_eq_left hd, tsum_eq_single 0, pow_zero, nTerm_one]
    intro k hk
    have hn : ¬ (p^k).Coprime N := fun h =>
      hp.coprime_iff_not_dvd.mp (h.of_dvd_left (dvd_pow_self p hk)) hd
    exact ite_eq_right hn
  have hs : Summable (fun k : ℕ => coeffE E (p^k) * (localX b p z)^k) :=
    summable_local E hp hz (fun n => (jacobiSym (b:ℤ) n : ℂ)) (jacobi_norm b)
      (fun k => by rw [jacobiSym.pow_right, Int.cast_pow])
  rw [ite_eq_right hd, numerator, twistDenom, ← localTerm_sum E hp t hs]
  apply tsum_congr
  intro k
  have hc := (hp.coprime_iff_not_dvd.mpr hd).pow_left k
  simp only [nTerm, ite_eq_left hc, modified_prime_pow E t hp, jacobiSym.pow_right, Int.cast_pow,
    cpow_nat_pow, localX, mul_pow, mul_assoc]

end Euler

open Euler

/-- Euler product in the integer variable for a fixed twist and square factor. -/
theorem hasProd_nSum (E : ShortCurve) (M b r : ℕ) [NeZero M] {z t : ℂ}
    (_h8 : 8 ∣ M) (_hb : active M b) (_hr : r ≠ 0) (hz : 10 < z.re) (ht : 70 < t.re) :
    HasProd (fun p : Nat.Primes => if p.val ∣ M*r then 1 else
      numerator E b p.val z t * (twistDenom E b p.val z)⁻¹) (nSum E M b r z t) := by
  rw [nSum_eq]
  have h := EulerProduct.eulerProduct_hasProd (nTerm_one E (M*r) b z t)
    (fun h => nTerm_mul E (M*r) b z t h)
    (nTerm_summable E (M*r) b z t hz (by linarith)).norm (nTerm_zero E (M*r) b z t)
  exact h.congr_fun fun p => (nTerm_prime_power E (M*r) b z t hz p.property).symm

#print axioms hasProd_nSum

end PrimeTwists.Moment
