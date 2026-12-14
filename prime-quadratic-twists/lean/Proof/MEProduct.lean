import MENormal

/-!
# Removing the level from the twisted series

A twist in the selected square class has trivial local signs at every prime
of the level. Multiplication by the untwisted Euler polynomials removes
these factors. Every remaining prime is odd, where the Kronecker symbol
coincides with the Jacobi symbol in the modified series.
-/
noncomputable section
namespace PrimeTwists.Moment
open TauCeti
open scoped Classical

namespace Euler

theorem kronecker_norm (b n : ℕ) : ‖(kroneckerSym (b:ℤ) n : ℂ)‖ ≤ 1 := by
  rcases kroneckerSym_trichotomy b n with h | h | h <;> simp [h]

/-- The sign at two is controlled by the congruence modulo eight. -/
theorem trivial_sign {M b p : ℕ} [NeZero M] (h8 : 8 ∣ M) (hb : active M b)
    (hp : p.Prime) (hd : p ∣ M) : kroneckerSym (b:ℤ) p = 1 := by
  have hl := weight_localClass h8 hb.2
  by_cases ht : p = 2
  · subst p
    have he : ((b:ℤ) : ZMod 8) = ((1:ℤ) : ZMod 8) :=
      (ZMod.intCast_eq_intCast_iff (b:ℤ) 1 8).mpr hl.1
    rw [Nat.cast_ofNat, kroneckerSym_two_right, he, Int.cast_one, map_one]
  let _ : Fact p.Prime := ⟨hp⟩
  rw [kroneckerSym_eq_legendreSym (b:ℤ) p ht,
    hl.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, NeZero.ne M⟩) hp, legendreSym.at_one]

variable (E : ShortCurve) (b : ℕ) (z : ℂ)

def twTerm (n : ℕ) : ℂ :=
  coeffE E n * (kroneckerSym (b:ℤ) n : ℂ) * (n:ℂ)^(-(1+z))

theorem twTerm_zero : twTerm E b z 0 = 0 := by
  simp [twTerm, coeff_zero]

theorem twTerm_one : twTerm E b z 1 = 1 := by
  simp [twTerm, coeff_one, kroneckerSym_one_right]

theorem twTerm_mul {m n : ℕ} (h : m.Coprime n) :
    twTerm E b z (m*n) = twTerm E b z m * twTerm E b z n := by
  by_cases hm : m = 0
  · simp [hm, twTerm_zero]
  by_cases hn : n = 0
  · simp [hn, twTerm_zero]
  have hm' : (m:ℤ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast hn
  simp only [twTerm, coeffE_mul E h, Nat.cast_mul, kroneckerSym_mul_right _ hm' hn',
    Int.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

theorem hasProd_full (hz : 10 < z.re) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, twTerm E b z (p.val^k)) (twistSeries E b z) :=
  EulerProduct.eulerProduct_hasProd (twTerm_one E b z) (fun h => twTerm_mul E b z h)
    (summable_coeff E hz (fun n => (kroneckerSym (b:ℤ) n : ℂ)) (kronecker_norm b)).norm
      (twTerm_zero E b z)

/-- Includes the two-adic factor as well as all bad primes. -/
theorem local_inverse (hz : 10 < z.re) {p : ℕ} (hp : p.Prime) :
    denom E p ((kroneckerSym (b:ℤ) p : ℂ) * (p:ℂ)^(-(1+z))) *
      (∑' k : ℕ, twTerm E b z (p^k)) = 1 := by
  let X := (kroneckerSym (b:ℤ) p : ℂ) * (p:ℂ)^(-(1+z))
  have hs : Summable (fun k : ℕ => coeffE E (p^k) * X^k) :=
    summable_local E hp hz (fun n => (kroneckerSym (b:ℤ) n : ℂ)) (kronecker_norm b)
      (fun k => by rw [Nat.cast_pow, kroneckerSym_pow_right, Int.cast_pow])
  have he (k : ℕ) : twTerm E b z (p^k) = coeffE E (p^k) * X^k := by
    rw [twTerm, cpow_nat_pow, Nat.cast_pow, kroneckerSym_pow_right, Int.cast_pow]
    simp only [X, mul_pow, mul_assoc]
  rw [tsum_congr he]
  exact denom_mul E hp hs

theorem hasProd_omit (M : ℕ) [NeZero M] :
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ M then denom E p.val ((p.val:ℂ)^(-(1+z))) else 1) (omitEuler E M z) := by
  let f (p : ℕ) := if p ∈ M.primeFactors then denom E p ((p:ℂ)^(-(1+z))) else 1
  have h : HasProd f (omitEuler E M z) := by
    have he : omitEuler E M z = ∏ p ∈ M.primeFactors, f p :=
      Finset.prod_congr rfl fun _ hp => (ite_eq_left hp).symm
    rw [he]
    exact hasProd_prod_of_ne_finset_one fun _ hp => ite_eq_right hp
  have hs : Function.mulSupport f ⊆ {p : ℕ | p.Prime} := by
    refine Function.mulSupport_subset_iff'.mpr fun p hp => ?_
    exact ite_eq_right (fun hm => hp (Nat.mem_primeFactors.mp hm).1)
  have hh := (hasProd_subtype_iff_of_mulSupport_subset hs).mpr h
  apply hh.congr_fun
  intro p
  have hp : p.val.Prime := p.property
  simp [f, Nat.mem_primeFactors, hp, NeZero.ne M]

end Euler

open Euler

/-- The base twisted series, with all Euler factors of the level removed. -/
theorem hasProd_twistSeries (E : ShortCurve) (M b : ℕ) [NeZero M] {z : ℂ}
    (h8 : 8 ∣ M) (hb : active M b) (hz : 10 < z.re) :
    HasProd (fun p : Nat.Primes => if p.val ∣ M then 1 else (twistDenom E b p.val z)⁻¹)
      (omitEuler E M z * twistSeries E b z) := by
  apply ((hasProd_omit E z M).mul (hasProd_full E b z hz)).congr_fun
  intro p
  have he := local_inverse E b z hz p.property
  by_cases hd : p.val ∣ M
  · rw [ite_eq_left hd, ite_eq_left hd]
    rw [trivial_sign h8 hb p.property hd, Int.cast_one, one_mul] at he
    exact he.symm
  · have h₂ : p.val ≠ 2 := fun h => hd (h.symm ▸ dvd_trans (by decide : 2 ∣ 8) h8)
    rw [kroneckerSym_eq_jacobiSym (b:ℤ) (p.property.odd_of_ne_two h₂)] at he
    rw [ite_eq_right hd, ite_eq_right hd, one_mul]
    exact (eq_inv_of_mul_eq_one_right he).symm

#print axioms hasProd_twistSeries

end PrimeTwists.Moment
