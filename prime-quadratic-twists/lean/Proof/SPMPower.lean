import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination

/-!
# Detecting exponents in a fixed finite quotient

Raising a unit modulo p^k to p−1 puts it in the p-primary subgroup.
This detects the p-part of every exponent giving one. We retain the
factor two in 2(2−α), so the argument also applies at p = 2.
-/

namespace PrimeTwists.ShaProof.Scalar

open PadicInt

variable {p : ℕ} [Fact p.Prime]

private theorem exponent_dvd {k t m : ℕ} (hk : 0 < k) {x : ZMod (p ^ k)}
    (ht : x ^ ((p - 1) * p ^ t) ≠ 1) (hm : m ≠ 0) (he : x ^ m = 1) :
    p ^ t ∣ m := by
  have hp : p.Prime := Fact.out
  have hx : IsUnit x := (isUnit_pow_iff hm).mp (he.symm ▸ isUnit_one)
  let w := hx.unit ^ (p-1)
  have hw : orderOf w ∣ p ^ (k-1) := by
    have hu : orderOf hx.unit ∣ Fintype.card (ZMod (p ^ k))ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk, Nat.mul_comm] at hu
    apply orderOf_dvd_of_pow_eq_one
    rw [show w = hx.unit ^ (p-1) by rfl, ← pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp hu
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp hw
  have hts : t < s := by
    by_contra! h
    have hn : orderOf w ∣ p ^ t := hs.symm ▸ pow_dvd_pow p h
    have hval := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hn)
    unfold w at hval
    rw [← pow_mul, Units.val_pow_eq_pow_val, Units.val_one] at hval
    exact ht hval
  have hu : hx.unit ^ m = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact he
  have hw' : w ^ m = 1 := by
    unfold w
    rw [← pow_mul, Nat.mul_comm, pow_mul, hu, one_pow]
  have hdiv := orderOf_dvd_of_pow_eq_one hw'
  rw [hs] at hdiv
  exact (pow_dvd_pow p hts.le).trans hdiv

private theorem refine_zero {q : ℤ_[p]} {n m : ℕ} (hle : n ≤ m)
    (hq : toZModPow m q = 0) : toZModPow n q = 0 := by
  rw [← zmod_cast_comp_toZModPow n m hle, RingHom.comp_apply, hq, map_zero]

/-- Solve the additive congruence to arbitrary precision while keeping
the determinant power distinct from one in a single fixed quotient. -/
theorem scalar_power (α : ℤ_[p]) (hα : α ≠ 2) (u : ℤ_[p])
    (hu : ∀ m : ℕ, 0 < m → u ^ m ≠ 1) :
    ∃ k : ℕ, ∀ n : ℕ, ∃ r : ℕ, toZModPow n (α + (r : ℤ_[p])) = 0 ∧
      toZModPow k (u ^ (4 + 2 * r)) ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hq : 2 * (2-α) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hα.symm)
  obtain ⟨t, ht⟩ := not_forall.mp (mt ext_of_toZModPow.mp hq)
  rw [map_zero] at ht
  have hut := hu ((p-1) * p^t) (Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos _))
  obtain ⟨k, hk⟩ := not_forall.mp (mt ext_of_toZModPow.mp hut)
  rw [map_pow, map_one] at hk
  have hk0 : 0 < k := by
    by_contra! h
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact hk (Subsingleton.elim _ _)
  refine ⟨k, fun n => ?_⟩
  let m := max n t
  let r := (-toZModPow m α).val
  have hr : toZModPow m (α + (r : ℤ_[p])) = 0 := by
    rw [map_add, map_natCast, show (r : ZMod (p ^ m)) = -toZModPow m α from
      ZMod.natCast_zmod_val _, add_neg_cancel]
  refine ⟨r, refine_zero (le_max_left n t) hr, ?_⟩
  intro he
  rw [map_pow] at he
  have hdiv := exponent_dvd hk0 hk (by omega : 4 + 2*r ≠ 0) he
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have hr' := refine_zero (le_max_right n t) hr
  rw [map_add, map_natCast] at hr'
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hz
  apply ht
  rw [map_mul, map_sub, map_ofNat]
  linear_combination hz - 2 * hr'

#print axioms scalar_power

end PrimeTwists.ShaProof.Scalar
