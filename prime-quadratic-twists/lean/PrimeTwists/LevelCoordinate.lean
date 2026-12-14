module

public import PrimeTwists.DyadicCoordinate

@[expose] public section

/-!
# Orientation at a prime dividing the level

The cyclic subgroup has order p^(e+1). At odd p its scalar determines
the trace-zero label modulo this order. At two the next binary digit
is needed to recover the scalar from the label.
-/

noncomputable section

namespace PrimeTwists.LevelCoordinate

open Orientations OrientationCube

/-- The modulus of the orientation label. -/
def modulus (p e : ℕ) : ℕ := if p = 2 then 2 ^ (e + 2) else p ^ (e + 1)

variable {p : ℕ}

private theorem nonzero (hp : p.Prime) {d : ℤ} (hs : @legendreSym p ⟨hp⟩ d = 1) :
    (d : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  exact zero_ne_one (((legendreSym.eq_zero_iff p d).mpr h).symm.trans hs)

private theorem odd_not_dvd_two (hp : p.Prime) (hp2 : p ≠ 2) : ¬(p : ℤ) ∣ 2 := by
  intro h
  have h' : p ∣ 2 := by exact_mod_cast h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')

/-- A unit square modulo an odd prime lifts to a unit square at every
positive exponent. Correct the root using an inverse of its derivative
modulo p. -/
theorem odd_lift (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) {d : ℤ}
    (hs : @legendreSym p ⟨hp⟩ d = 1) :
    ∃ t : ℤ, d ≡ t ^ 2 [ZMOD (p : ℤ) ^ (e + 1)] ∧ ¬(p : ℤ) ∣ t := by
  have : Fact p.Prime := ⟨hp⟩
  have hd := nonzero hp hs
  have hroot (k : ℕ) (t : ℤ) (ht : d ≡ t ^ 2 [ZMOD (p : ℤ) ^ (k + 1)]) :
      ¬(p : ℤ) ∣ t := by
    intro h
    apply hd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have h₁ := ht.of_dvd (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k))
    simpa only [sub_add_cancel] using
      dvd_add h₁.symm.dvd (h.trans (dvd_pow_self t (by decide : 2 ≠ 0)))
  induction e with
  | zero =>
    obtain ⟨a, ha⟩ := (legendreSym.eq_one_iff p hd).mp hs
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective a
    have ht : d ≡ t ^ 2 [ZMOD (p : ℤ) ^ (0 + 1)] := by
      rw [pow_one, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, sq]
      exact ha
    exact ⟨t, ht, hroot _ _ ht⟩
  | succ e ih =>
    obtain ⟨t, ht, hu⟩ := ih
    have hp' := Nat.prime_iff_prime_int.mp hp
    obtain ⟨a, b, hab⟩ := hp'.coprime_iff_not_dvd.mpr
      (show ¬ (p : ℤ) ∣ 2 * t from fun h =>
        (hp'.dvd_or_dvd h).elim (odd_not_dvd_two hp hp2) hu)
    let δ := d - t ^ 2
    have hδ : (p : ℤ) ^ (e + 1) ∣ δ := ht.symm.dvd
    have hδ' := (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero e)).trans hδ
    have hi : (p : ℤ) ∣ 1 - 2 * t * b := by
      refine ⟨a, ?_⟩
      linear_combination -hab
    let z := t + δ * b
    have hz : d ≡ z ^ 2 [ZMOD (p : ℤ) ^ (e + 1 + 1)] := by
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd, pow_succ,
        show d - z ^ 2 = δ * (1 - 2 * t * b - δ * b ^ 2) by unfold z δ; ring]
      exact mul_dvd_mul hδ (dvd_sub hi (dvd_mul_of_dvd_left hδ' _))
    exact ⟨z, hz, hroot _ _ hz⟩

/-- The two opposite labels allowed by the quadratic equation at the level. -/
def factor (hp : p.Prime) (e : ℕ) (c : ℤ) (h8 : 1 - 4 * c ≡ 1 [ZMOD 8])
    (hs : @legendreSym p ⟨hp⟩ (1 - 4 * c) = 1) : LocalFactor (modulus p e) where
  large := by
    by_cases hp2 : p = 2
    · subst p
      exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ e + 2))
    · rw [modulus, ite_eq_right hp2]
      exact lt_of_lt_of_le (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
        (Nat.le_self_pow (Nat.succ_ne_zero e) p)
  allowed := LevelChoice ((p : ℤ) ^ (e + 1)) c
  choices := by
    by_cases hp2 : p = 2
    · subst p
      have hc : 2 ∣ c := by
        rw [Int.modEq_iff_dvd] at h8
        omega
      exact dyadic_choices c hc e
    · obtain ⟨t, ht, hu⟩ := odd_lift hp hp2 e hs
      rw [modulus, ite_eq_right hp2]
      exact odd_choices hp hp2 e c t ht hu

theorem factor_allowed (hp : p.Prime) (e : ℕ) (c : ℤ) (h8 : 1 - 4 * c ≡ 1 [ZMOD 8])
    (hs : @legendreSym p ⟨hp⟩ (1 - 4 * c) = 1) (u : (ZMod (modulus p e))ˣ) :
    (factor hp e c h8 hs).allowed u ↔ LevelChoice ((p : ℤ) ^ (e + 1)) c u := Iff.rfl

/-- The chosen label modulus retains precisely the subgroup scalar. -/
theorem label_eq_iff (hp : p.Prime) (e : ℕ) (a b : ℤ) :
    (label a : ZMod (modulus p e)) = label b ↔ (a : ZMod (p ^ (e + 1))) = b := by
  rw [ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff, Nat.cast_pow]
  by_cases hp2 : p = 2
  · subst p
    simp only [modulus, ite_true, Nat.cast_pow, Nat.cast_ofNat]
    exact dyadic_label_iff (e + 1) a b
  · rw [modulus, ite_eq_right hp2, Nat.cast_pow]
    exact odd_label_iff (Nat.prime_iff_prime_int.mp hp) (odd_not_dvd_two hp hp2) _ a b

/-- The trace-zero orientation label of a subgroup scalar. -/
def encode (p e : ℕ) (z : ZMod (p ^ (e + 1))) : ZMod (modulus p e) :=
  (label (z.cast : ℤ) : ZMod (modulus p e))

theorem encode_intCast (hp : p.Prime) (e : ℕ) (a : ℤ) :
    encode p e a = label a :=
  (label_eq_iff hp e _ _).mpr (ZMod.intCast_zmod_cast _)

theorem encode_injective (hp : p.Prime) (e : ℕ) : Function.Injective (encode p e) := by
  intro z w he
  have h := (label_eq_iff hp e _ _).mp he
  rwa [ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast] at h

/-- Recover the subgroup scalar. Only the values on actual labels are used. -/
def decode (p e : ℕ) (u : (ZMod (modulus p e))ˣ) : ZMod (p ^ (e + 1)) :=
  Function.invFun (encode p e) u.val

theorem decode_label (hp : p.Prime) (e : ℕ) {a : ℤ} {u : (ZMod (modulus p e))ˣ}
    (hu : (u : ZMod (modulus p e)) = label a) : decode p e u = a := by
  rw [decode, hu, ← encode_intCast hp]
  exact Function.leftInverse_invFun (encode_injective hp e) _

theorem encode_decode (hp : p.Prime) (e : ℕ) (c : ℤ) (h8 : 1 - 4 * c ≡ 1 [ZMOD 8])
    (hs : @legendreSym p ⟨hp⟩ (1 - 4 * c) = 1) {u : (ZMod (modulus p e))ˣ}
    (hu : (factor hp e c h8 hs).allowed u) : encode p e (decode p e u) = u := by
  obtain ⟨a, _, ha⟩ := (factor_allowed hp e c h8 hs u).mp hu
  rw [decode_label hp e ha.symm, encode_intCast hp, ha]

theorem decode_injOn (hp : p.Prime) (e : ℕ) (c : ℤ) (h8 : 1 - 4 * c ≡ 1 [ZMOD 8])
    (hs : @legendreSym p ⟨hp⟩ (1 - 4 * c) = 1) :
    Set.InjOn (decode p e) {u | (factor hp e c h8 hs).allowed u} := by
  intro u hu v hv he
  apply Units.ext
  rw [← encode_decode hp e c h8 hs hu, ← encode_decode hp e c h8 hs hv, he]

section Action

variable {N R : Type*} [AddCommGroup N] [Ring R] [CharZero R] [NoZeroDivisors R]

/-- An additive coordinate on the whole lattice. Use the scalar action
directly at odd primes and its lifted value at two. -/
def r (_hp : p.Prime) (e : ℕ) (ι : N →+ R)
    (h : ∀ x, ∃ (a : ℤ) (y : R), ι x = a • (1 : R) + (2 : ℕ) • y)
    (φ : R →+* ZMod (p ^ (e + 1))) : N →+ ZMod (modulus p e) :=
  if hp2 : p = 2 then by
    subst p
    exact DyadicCoordinate.r (Nat.succ_pos e) 1 ι h φ.toAddMonoidHom (map_one φ)
  else
    let π := ZMod.castHom (show modulus p e ∣ p ^ (e + 1) by
      rw [modulus, ite_eq_right hp2]) (ZMod (modulus p e))
    π.toAddMonoidHom.comp (φ.toAddMonoidHom.comp ι)

variable (hp : p.Prime) (e : ℕ) (ι : N →+ R)
    (h : ∀ x, ∃ (a : ℤ) (y : R), ι x = a • (1 : R) + (2 : ℕ) • y)
    (φ : R →+* ZMod (p ^ (e + 1)))

theorem r_label {x : N} {y : R} {a : ℤ} (hx : ι x = 2 * y - 1)
    (ha : (a : ZMod (p ^ (e + 1))) = φ y) :
    r hp e ι h φ x = (label a : ZMod (modulus p e)) := by
  by_cases hp2 : p = 2
  · subst p
    have hx' : ι x = -(1 : R) + (2 : ℕ) • y := by
      rw [hx, sub_eq_add_neg, nsmul_eq_mul, Nat.cast_ofNat, add_comm]
    exact DyadicCoordinate.r_label (Nat.succ_pos e) 1 ι h φ.toAddMonoidHom
      (map_one φ) hx' ha
  · rw [r, dite_eq_right hp2]
    have hφ : φ (ι x) = (label a : ZMod (p ^ (e + 1))) := by
      rw [hx, map_sub, map_mul, map_ofNat, ← ha, map_one,
        label, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
    change ZMod.castHom (show modulus p e ∣ p ^ (e + 1) by
      rw [modulus, ite_eq_right hp2]) (ZMod (modulus p e)) (φ (ι x)) = _
    rw [hφ, map_intCast]

theorem r_encode {x : N} {y : R} (hx : ι x = 2 * y - 1) :
    r hp e ι h φ x = encode p e (φ y) :=
  r_label hp e ι h φ hx (ZMod.intCast_zmod_cast _)

theorem r_eq_iff {x x' : N} {y y' : R} (hx : ι x = 2 * y - 1)
    (hx' : ι x' = 2 * y' - 1) : r hp e ι h φ x = r hp e ι h φ x' ↔ φ y = φ y' := by
  rw [r_encode hp e ι h φ hx, r_encode hp e ι h φ hx', (encode_injective hp e).eq_iff]

theorem decode_r {x : N} {y : R} (hx : ι x = 2 * y - 1)
    {u : (ZMod (modulus p e))ˣ} (hu : (u : ZMod (modulus p e)) = r hp e ι h φ x) :
    decode p e u = φ y := by
  rw [decode, hu, r_encode hp e ι h φ hx]
  exact Function.leftInverse_invFun (encode_injective hp e) _

/-- The quadratic equation in the order follows by cancelling four
before reducing modulo the subgroup order, including at two. -/
theorem generator_eq {c : ℤ} {x y : R} (hx : x = 2 * y - 1)
    (hsq : x ^ 2 = ((1 - 4 * c : ℤ) : R)) : y ^ 2 - y + (c : R) = 0 := by
  have h4 : (4 : R) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  rw [mul_zero, show 4 * (y ^ 2 - y + (c : R)) = x ^ 2 - ((1 - 4 * c : ℤ) : R) by
    rw [hx, Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
    noncomm_ring]
  exact sub_eq_zero.mpr hsq

private theorem root_dvd {x : N} {y : R} {a c : ℤ} (hx : ι x = 2 * y - 1)
    (hsq : (ι x) ^ 2 = ((1 - 4 * c : ℤ) : R)) (ha : (a : ZMod (p ^ (e + 1))) = φ y) :
    (p : ℤ) ^ (e + 1) ∣ generatorPolynomial c a := by
  have hr := congrArg φ (generator_eq hx hsq)
  rw [map_add, map_sub, map_pow, map_intCast, map_zero, ← ha] at hr
  have hz : (generatorPolynomial c a : ZMod (p ^ (e + 1))) = 0 := by
    rw [generatorPolynomial, Int.cast_add, Int.cast_sub, Int.cast_pow]
    exact hr
  simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz

end Action

section Membership

variable {N R : Type*} [AddCommGroup N] [Ring R] [CharZero R] [NoZeroDivisors R]
    (hp : p.Prime) (e : ℕ) (c : ℤ) (h8 : 1 - 4 * c ≡ 1 [ZMOD 8])
    (hs : @legendreSym p ⟨hp⟩ (1 - 4 * c) = 1)
    (ι : N →+ R) (h : ∀ x, ∃ (a : ℤ) (y : R), ι x = a • (1 : R) + (2 : ℕ) • y)
    (φ : R →+* ZMod (p ^ (e + 1)))

include hs in
private theorem label_unit {a : ℤ} (ha : (p : ℤ) ^ (e + 1) ∣ generatorPolynomial c a) :
    IsUnit (label a : ZMod (modulus p e)) := by
  have hdiv : (p : ℤ) ∣ label a ^ 2 - (1 - 4 * c) := by
    rw [show label a ^ 2 - (1 - 4 * c) = 4 * generatorPolynomial c a by
      unfold label generatorPolynomial
      ring]
    exact dvd_mul_of_dvd_right ((dvd_pow_self _ (Nat.succ_ne_zero e)).trans ha) _
  have hnd : ¬(p : ℤ) ∣ label a := by
    intro hd
    apply nonzero hp hs
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have hd' := hd.trans (dvd_pow_self (label a) (by decide : 2 ≠ 0))
    simpa only [sub_sub_cancel] using dvd_sub hd' hdiv
  by_cases hp2 : p = 2
  · subst p
    exact unit_at_power Nat.prime_two (e + 2) _ hnd
  · rw [modulus, ite_eq_right hp2]
    exact unit_at_power hp (e + 1) _ hnd

/-- A vector with the prescribed square has a unit coordinate satisfying
the local factor whenever one plus the vector has the indicated half. -/
theorem r_mem {x : N} {y : R} (hx : ι x = 2 * y - 1)
    (hsq : (ι x) ^ 2 = ((1 - 4 * c : ℤ) : R)) :
    ∃ u : (ZMod (modulus p e))ˣ, (u : ZMod (modulus p e)) = r hp e ι h φ x ∧
      (factor hp e c h8 hs).allowed u := by
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (φ y)
  have hd := root_dvd e ι φ hx hsq ha
  have hu := label_unit hp e c hs hd
  exact ⟨hu.unit, hu.unit_spec.trans (r_label hp e ι h φ hx ha).symm, a, hd, hu.unit_spec.symm⟩

include h8 hs in
theorem r_unit {x : N} {y : R} (hx : ι x = 2 * y - 1)
    (hsq : (ι x) ^ 2 = ((1 - 4 * c : ℤ) : R)) : IsUnit (r hp e ι h φ x) := by
  obtain ⟨u, hu, _⟩ := r_mem hp e c h8 hs ι h φ hx hsq
  rw [← hu]
  exact u.isUnit

theorem r_allowed {x : N} {y : R} (hx : ι x = 2 * y - 1)
    (hsq : (ι x) ^ 2 = ((1 - 4 * c : ℤ) : R))
    {u : (ZMod (modulus p e))ˣ} (hu : (u : ZMod (modulus p e)) = r hp e ι h φ x) :
    (factor hp e c h8 hs).allowed u := by
  obtain ⟨v, hv, hv'⟩ := r_mem hp e c h8 hs ι h φ hx hsq
  rwa [show u = v from Units.ext (hu.trans hv.symm)]

/-- For any allowed unit, testing the full coordinate is equivalent to
testing the scalar on the cyclic subgroup. -/
theorem r_eq_unit_iff {x : N} {y : R} (hx : ι x = 2 * y - 1)
    {u : (ZMod (modulus p e))ˣ} (hu : (factor hp e c h8 hs).allowed u) :
    r hp e ι h φ x = u ↔ φ y = decode p e u := by
  rw [r_encode hp e ι h φ hx, ← encode_decode hp e c h8 hs hu, (encode_injective hp e).eq_iff]

end Membership

#print axioms modulus
#print axioms r_mem
#print axioms r_unit
#print axioms r_allowed
#print axioms r_eq_unit_iff
#print axioms generator_eq
#print axioms r
#print axioms r_label
#print axioms r_encode
#print axioms r_eq_iff
#print axioms decode_r
#print axioms label_eq_iff
#print axioms encode
#print axioms encode_intCast
#print axioms encode_injective
#print axioms decode
#print axioms decode_label
#print axioms encode_decode
#print axioms decode_injOn
#print axioms odd_lift
#print axioms factor
#print axioms factor_allowed

end PrimeTwists.LevelCoordinate

end
