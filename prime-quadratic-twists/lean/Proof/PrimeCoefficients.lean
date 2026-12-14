import ClassCharacter
import RealSplit

/-!
# Matching eigenvalues at the primes suffices

The bad primes matter. The recurrence there comes from U rather than
the good-prime Hecke equation. The proof covers every level exponent.
-/

noncomputable section
namespace PrimeTwists.Canonical
open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup HeckeRing.GL2 TauCeti

abbrev fourier {N : ℕ} [NeZero N] (g : Newform N 2) (m : ℕ) :=
  (qExpansion 1 g.toCuspForm).coeff m

variable {N : ℕ} [NeZero N] (g : Newform N 2) (hχ : g.χ = 1)
include hχ

private theorem hecke_coeff (p : ℕ) (hp : p.Prime) (m : ℕ) :
    fourier g (p*m) = fourier g p * fourier g m -
      if p ∣ m then ((if p ∣ N then (0:ℤ) else (p:ℤ)) : ℂ) * fourier g (m/p) else 0 := by
  by_cases h : p ∣ N
  · have he := (heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul 2 hp h _).mp
      (g.heckeUCuspNat_eq_qExpansion_coeff_smul hp h) m
    simpa [h, fourier] using he
  · have he := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp
      (hp.coprime_iff_not_dvd.mpr h) g.mem_charSpace _).mp
      (g.heckeTCuspNat_eq_qExpansion_coeff_smul hp) m
    rw [hχ, MonoidHom.one_apply, Units.val_one, one_mul, show (2:ℤ)-1=1 by decide, zpow_one] at he
    simpa [h, fourier] using he

variable (E : ShortCurve) (hN : N = conductor E)
    (he : ∀ p : ℕ, p.Prime → fourier g p = (E.model.LFunction p : ℂ))
    (rec : ∀ p : ℕ, p.Prime → ∀ k : ℕ, E.model.LFunction (p ^ (k+2)) =
      E.model.LFunction p * E.model.LFunction (p ^ (k+1)) -
      (if p ∣ conductor E then (0:ℤ) else (p:ℤ)) * E.model.LFunction (p ^ k))

include hN he rec

theorem extend_power (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : ¬ p ∣ a) (k : ℕ) :
    fourier g (p^k*a) = (E.model.LFunction (p^k) : ℂ) * fourier g a := by
  induction k using Nat.twoStepInduction with
  | zero => simp [(WeierstrassCurve.isMultiplicative_LFunction E.model).map_one]
  | one => rw [pow_one, hecke_coeff g hχ p hp, he p hp, ite_eq_right ha, sub_zero]
  | more k hk hk' =>
    have hd : p ∣ p ^ (k+1) * a := dvd_mul_of_dvd_left
      (dvd_pow_self p (Nat.succ_ne_zero _)) _
    have hd' : (p ^ (k+1) * a) / p = p^k*a := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [pow_succ' p (k+1), mul_assoc, hecke_coeff g hχ p hp, he p hp, ite_eq_left hd, hd',
      hk, hk', ← pow_succ' p (k+1), rec p hp, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    by_cases h : p ∣ N
    · have h' : p ∣ conductor E := hN ▸ h
      simp only [h,h', ite_true, Int.cast_zero]
      ring
    · have h' : ¬ p ∣ conductor E := hN ▸ h
      simp only [h,h', ite_false]
      ring

theorem all_coefficients (n : ℕ) (hn : n ≠ 0) : fourier g n = (E.model.LFunction n : ℂ) := by
  have hl := WeierstrassCurve.isMultiplicative_LFunction E.model
  induction n using Nat.recOnPrimePow with
  | zero => contradiction
  | one => rw [hl.map_one, Int.cast_one]; exact g.isNorm
  | prime_pow_mul a p k hp ha _ ih =>
    rw [extend_power g hχ E hN he rec p hp a ha, ih (right_ne_zero_of_mul hn),
      hl.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr ha).pow_left k), Int.cast_mul]

#print axioms all_coefficients
end PrimeTwists.Canonical
