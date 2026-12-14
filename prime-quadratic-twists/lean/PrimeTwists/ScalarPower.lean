module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# Detecting a power of a principal two-adic unit

For a fixed nontrivial unit congruent to one modulo four, a sufficiently
high finite quotient detects all powers whose exponents have bounded
two-adic divisibility. The bound comes from a quotient that
distinguishes the prescribed additive parameter from two.
-/

namespace PrimeTwists.Kummer

open PadicInt

/-- Squaring is injective on the units congruent to one modulo four.
At every iteration, the opposite sign is ruled out already modulo four. -/
theorem pow_two_injective {x y : ℤ_[2]} (hx : toZModPow 2 x = 1)
    (hy : toZModPow 2 y = 1) (t : ℕ) (he : x ^ (2 ^ t) = y ^ (2 ^ t)) : x = y := by
  induction t with
  | zero => simpa using he
  | succ t ih =>
    rw [pow_succ, pow_mul, pow_mul] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact ih h
    · have h' := congrArg (toZModPow 2) h
      rw [map_pow, hx, one_pow, map_neg, map_pow, hy, one_pow] at h'
      exact ((by decide : (1 : ZMod (2 ^ 2)) ≠ -1) h').elim

/-- In a finite two-power quotient, failure of the power with exponent
2^t to be one forces every exponent giving one to be divisible by 2^(t+1). -/
private theorem exponent_dvd {k t m : ℕ} (hk : 0 < k) {x : ZMod (2 ^ k)}
    (ht : x ^ (2 ^ t) ≠ 1) (hm : m ≠ 0) (he : x ^ m = 1) :
    2 ^ (t + 1) ∣ m := by
  have hx : IsUnit x := (isUnit_pow_iff hm).mp (he.symm ▸ isUnit_one)
  let w := hx.unit
  have hw : orderOf w ∣ 2 ^ (k - 1) := by
    have h : orderOf w ∣ Fintype.card (ZMod (2 ^ k))ˣ := orderOf_dvd_card
    simpa only [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two hk,
      Nat.reduceSub, mul_one] using h
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hw
  have hts : t < s := by
    by_contra! h
    have hn : orderOf w ∣ 2 ^ t := hs.symm ▸ pow_dvd_pow 2 h
    have hp := orderOf_dvd_iff_pow_eq_one.mp hn
    apply ht
    have hval := congrArg Units.val hp
    rw [Units.val_pow_eq_pow_val, Units.val_one] at hval
    exact hval
  have hp : w ^ m = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact he
  have hdiv := orderOf_dvd_of_pow_eq_one hp
  rw [hs] at hdiv
  exact (pow_dvd_pow 2 hts).trans hdiv

private theorem refine_zero {q : ℤ_[2]} {n m : ℕ} (hle : n ≤ m)
    (hq : toZModPow m q = 0) : toZModPow n q = 0 := by
  rw [← zmod_cast_comp_toZModPow n m hle, RingHom.comp_apply, hq, map_zero]

/-- The additive congruence can be solved to arbitrary precision while
one fixed quotient witnesses a nonidentity scalar power. -/
theorem scalar_power (α : ℤ_[2]) (hα : α ≠ 2) (u : ℤ_[2]) (hu : u ≠ 1)
    (hu4 : toZModPow 2 u = 1) :
    ∃ k : ℕ, ∀ n : ℕ, ∃ r : ℕ, toZModPow n (α + (r : ℤ_[2])) = 0 ∧
      toZModPow k (u ^ (4 + 2 * r)) ≠ 1 := by
  obtain ⟨t, ht⟩ := not_forall.mp (mt ext_of_toZModPow.mp hα)
  have hut : u ^ (2 ^ t) ≠ 1 := by
    intro h
    exact hu (pow_two_injective hu4 (map_one _) t (by rw [h, one_pow]))
  obtain ⟨k, hk⟩ := not_forall.mp (mt ext_of_toZModPow.mp hut)
  rw [map_pow, map_one] at hk
  have hk0 : 0 < k := by
    by_contra! h
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero h
    have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
    exact hk (Subsingleton.elim _ _)
  refine ⟨k, fun n => ?_⟩
  let m := max n t
  let r := (-toZModPow m α).val
  have hr : toZModPow m (α + (r : ℤ_[2])) = 0 := by
    rw [map_add, map_natCast, show (r : ZMod (2 ^ m)) = -toZModPow m α from
      ZMod.natCast_zmod_val _, add_neg_cancel]
  refine ⟨r, refine_zero (le_max_left n t) hr, ?_⟩
  intro he
  rw [map_pow] at he
  have hdiv := exponent_dvd hk0 hk (by omega : 4 + 2 * r ≠ 0) he
  rw [pow_succ', show 4 + 2 * r = 2 * (2 + r) by omega] at hdiv
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdiv
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hr' := refine_zero (le_max_right n t) hr
  rw [map_add, map_natCast] at hr'
  rw [Nat.cast_add, Nat.cast_ofNat] at hz
  apply ht
  rw [map_ofNat]
  exact add_right_cancel (hr'.trans hz.symm)

#print axioms pow_two_injective
#print axioms scalar_power

end PrimeTwists.Kummer
