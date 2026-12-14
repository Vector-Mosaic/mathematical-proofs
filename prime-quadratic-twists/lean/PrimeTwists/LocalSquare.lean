module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import PrimeTwists.Residues
public import PrimeTwists.Seed

@[expose] public section

/-!
# Prescribed local unit square classes

Hensel's inequality for the equation u X² = x is strict modulo an
odd prime and modulo eight at the dyadic prime. This identifies the
finite tests with the unit square classes of arbitrary local units.
-/

namespace PrimeTwists.Seed

open PadicInt

/-- Membership in the orbit of u under multiplication by unit squares. -/
def PadicClass {p : ℕ} [Fact p.Prime] (x u : ℤ_[p]) : Prop :=
  ∃ t : ℤ_[p]ˣ, x = u * (t : ℤ_[p]) ^ 2

namespace PadicClass

variable {p : ℕ} [Fact p.Prime] {x y u : ℤ_[p]}

theorem isUnit (h : PadicClass x u) (hu : IsUnit u) : IsUnit x := by
  obtain ⟨t, rfl⟩ := h
  exact hu.mul (t.isUnit.pow _)

theorem symm (h : PadicClass x u) : PadicClass u x := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t⁻¹, by rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]⟩

theorem trans (hxy : PadicClass x y) (hyu : PadicClass y u) : PadicClass x u := by
  obtain ⟨s, rfl⟩ := hxy
  obtain ⟨t, rfl⟩ := hyu
  exact ⟨t * s, by rw [Units.val_mul, mul_pow, mul_assoc]⟩

theorem congr_right (h : PadicClass y u) : PadicClass x y ↔ PadicClass x u :=
  ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

/-- For a prescribed unit, this is equivalently a unit condition on x
and a square quotient in the p-adic field. -/
theorem field_iff (hu : IsUnit u) :
    PadicClass x u ↔ IsUnit x ∧ IsSquare ((x : ℚ_[p]) / (u : ℚ_[p])) := by
  have hne : (u : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hu.ne_zero
  rw [isSquare_iff_exists_sq]
  constructor
  · intro h
    refine ⟨h.isUnit hu, ?_⟩
    obtain ⟨t, rfl⟩ := h
    refine ⟨((t : ℤ_[p]) : ℚ_[p]), ?_⟩
    rw [PadicInt.coe_mul, PadicInt.coe_pow, mul_div_cancel_left₀ _ hne]
  · rintro ⟨hx, t, ht⟩
    have hn : ‖t‖ ^ 2 = 1 := by
      rw [← norm_pow, ← ht, norm_div, norm_coe, norm_coe, PadicInt.isUnit_iff.mp hx,
        PadicInt.isUnit_iff.mp hu, one_div, inv_one]
    have hone : ‖t‖ = 1 := by
      have hnn := norm_nonneg t
      nlinarith
    refine ⟨mkUnits hone, PadicInt.ext ?_⟩
    rw [PadicInt.coe_mul, PadicInt.coe_pow, mkUnits_eq, mul_comm]
    exact (div_eq_iff hne).mp ht

open Polynomial in
private theorem hensel (hu : IsUnit u) {a : ℤ_[p]} (ha : IsUnit a)
    (h : ‖u * a ^ 2 - x‖ < ‖(2 : ℤ_[p])‖ ^ 2) : PadicClass x u := by
  let F : Polynomial ℤ_[p] := C u * X ^ 2 - C x
  have hF (b : ℤ_[p]) : F.aeval b = u * b ^ 2 - x := by simp [F]
  have hd (b : ℤ_[p]) : ‖F.derivative.aeval b‖ = ‖(2 : ℤ_[p])‖ * ‖b‖ := by
    simp [F, one_add_one_eq_two, PadicInt.isUnit_iff.mp hu]
  have hh : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rwa [hF, hd, PadicInt.isUnit_iff.mp ha, mul_one]
  obtain ⟨t, ht, _, hdt, _⟩ := hensels_lemma hh
  rw [hF, sub_eq_zero] at ht
  rw [hd, hd, PadicInt.isUnit_iff.mp ha] at hdt
  have ht' : IsUnit t := PadicInt.isUnit_iff.mpr
    (mul_left_cancel₀ (norm_ne_zero_iff.mpr two_ne_zero) hdt)
  exact ⟨ht'.unit, ht.symm⟩

/-- The odd-prime test uses one unit square in the residue field. -/
theorem odd (hp : p ≠ 2) (hu : IsUnit u) : PadicClass x u ↔
    ∃ t : (ZMod p)ˣ, toZMod x = toZMod u * (t : ZMod p) ^ 2 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Units.map toZMod.toMonoidHom t, by rw [map_mul, map_pow]; rfl⟩
  · rintro ⟨t, ht⟩
    let a : ℤ_[p] := t.val.val
    have ha : IsUnit a := PadicInt.isUnit_iff.mpr
      (norm_natCast_eq_one_iff.mpr (ZMod.val_coe_unit_coprime t).symm)
    apply hensel hu ha
    have h2 : ‖(2 : ℤ_[p])‖ = 1 := by
      simpa only [Nat.cast_ofNat] using
        (norm_natCast_eq_one_iff (p := p) (n := 2)).mpr
          ((Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr hp)
    rw [h2, one_pow, ← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal,
      ← ker_toZMod, RingHom.mem_ker, map_sub, map_mul, map_pow, ht]
    simp only [a, map_natCast, ZMod.natCast_zmod_val, sub_self]

/-- The dyadic derivative has norm 1/2, so congruence modulo eight
is strong enough for the strict Hensel inequality. -/
theorem two {x u : ℤ_[2]} (hu : IsUnit u) :
    PadicClass x u ↔ toZModPow 3 x = toZModPow 3 u := by
  constructor
  · rintro ⟨t, rfl⟩
    have hs : ∀ a b : ZMod (2 ^ 3), a * b = 1 → a ^ 2 = 1 := by decide
    have h := hs (toZModPow 3 (t : ℤ_[2])) (toZModPow 3 (t⁻¹ : ℤ_[2]ˣ)) (by
      rw [← map_mul, Units.mul_inv, map_one])
    rw [map_mul, map_pow, h, mul_one]
  · intro h
    apply hensel hu isUnit_one
    rw [one_pow, mul_one]
    have hb : ‖u - x‖ ≤ (2 : ℝ) ^ (-(3 : ℕ) : ℤ) := by
      have hh := (norm_le_pow_iff_mem_span_pow (u - x) 3).mpr (by
        rw [← ker_toZModPow, RingHom.mem_ker, map_sub, h, sub_self])
      exact_mod_cast hh
    refine lt_of_le_of_lt hb ?_
    have h2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
      simpa only [Nat.cast_ofNat] using norm_p (p := 2)
    rw [h2]
    norm_num

/-- An arbitrary prescribed unit admits a natural representative.
Take its least residue modulo eight at two, and modulo p otherwise. -/
theorem representative (v : ℤ_[p]ˣ) :
    ∃ n : ℕ, n.Coprime p ∧ PadicClass (n : ℤ_[p]) v := by
  suffices ∃ n : ℕ, PadicClass (n : ℤ_[p]) v by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, (norm_natCast_eq_one_iff.mp
      (PadicInt.isUnit_iff.mp (hn.isUnit v.isUnit))).symm, hn⟩
  by_cases hp : p = 2
  · subst p
    refine ⟨(toZModPow 3 (v : ℤ_[2])).val, (two v.isUnit).mpr ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  · refine ⟨(toZMod (v : ℤ_[p])).val, (odd hp v.isUnit).mpr ⟨1, ?_⟩⟩
    rw [map_natCast, ZMod.natCast_zmod_val, Units.val_one, one_pow, mul_one]

theorem nat_iff {m u : ℕ} (hu : u.Coprime p) :
    PadicClass (m : ℤ_[p]) u ↔
      (p = 2 → (m : ℤ) ≡ u [ZMOD 8]) ∧ legendreSym p m = legendreSym p u := by
  have hu' : IsUnit (u : ℤ_[p]) := PadicInt.isUnit_iff.mpr (norm_natCast_eq_one_iff.mpr hu.symm)
  have h8 : (m : ℤ) ≡ u [ZMOD 8] ↔
      toZModPow 3 (m : ℤ_[2]) = toZModPow 3 (u : ℤ_[2]) := by
    simpa only [map_natCast, Int.cast_natCast, Nat.cast_ofNat] using
      (ZMod.intCast_eq_intCast_iff (m : ℤ) (u : ℤ) 8).symm
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact h8.mpr ((two hu').mp h)
    · have hm : m.Coprime p := (norm_natCast_eq_one_iff.mp
        (PadicInt.isUnit_iff.mp (h.isUnit hu'))).symm
      rw [← residueSig_prime hm hu, residueSig_eq_iff hm hu]
      obtain ⟨t, ht⟩ := h
      refine ⟨Units.map toZMod.toMonoidHom t, ?_⟩
      have ht' := congrArg toZMod ht
      rw [map_natCast, map_mul, map_natCast, map_pow] at ht'
      exact ht'
  · rintro ⟨h2, hs⟩
    by_cases hp : p = 2
    · subst p
      exact (two hu').mpr (h8.mp (h2 rfl))
    · have hm : m.Coprime p := by
        rw [← ZMod.isUnit_iff_coprime, isUnit_iff_ne_zero]
        intro h0
        have hz := (legendreSym.eq_zero_iff p m).mpr (by rwa [Int.cast_natCast])
        rw [hs, legendreSym.eq_zero_iff, Int.cast_natCast] at hz
        exact ((ZMod.isUnit_iff_coprime _ _).mpr hu).ne_zero hz
      rw [← residueSig_prime hm hu, residueSig_eq_iff hm hu] at hs
      simpa only [odd hp hu', map_natCast] using hs

end PadicClass

/-- The finite prescription and the local unit square classes agree
for all natural parameters, without an extra coprimality condition on m. -/
theorem prescribed_iff_padic (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (u : ℕ → ℕ) (hu : ∀ p ∈ S, (u p).Coprime p) (m : ℕ) :
    Prescribed S u m ↔ ∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨hS p hp⟩
      PadicClass (m : ℤ_[p]) (u p) := by
  constructor
  · intro h p hp
    let _ : Fact p.Prime := ⟨hS p hp⟩
    exact (PadicClass.nat_iff (hu p hp)).mpr
      ⟨fun e => by subst p; exact h.1, h.2 p hp (hS p hp)⟩
  · intro h
    refine ⟨((PadicClass.nat_iff (hu 2 h2)).mp (h 2 h2)).1 rfl, ?_⟩
    intro p hp hprime
    let _ : Fact p.Prime := ⟨hprime⟩
    exact ((PadicClass.nat_iff (hu p hp)).mp (h p hp)).2

/-- Independent choices of p-adic units at the prescribed primes. -/
abbrev PadicUnits (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :=
  ∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨hS p hp⟩
    ℤ_[p]ˣ

/-- The image of m lies in the prescribed unit square class at every prime of S. -/
def AtUnits (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (v : PadicUnits S hS) (m : ℕ) : Prop :=
  ∀ p, ∀ hp : p ∈ S, letI : Fact p.Prime := ⟨hS p hp⟩
    PadicClass (m : ℤ_[p]) (v p hp)

/-- The same natural representatives work simultaneously for all m. -/
theorem exists_padic_representatives (S : Finset ℕ) (h2 : 2 ∈ S) (hS : ∀ p ∈ S, p.Prime)
    (v : PadicUnits S hS) :
    ∃ u : ℕ → ℕ, (∀ p ∈ S, (u p).Coprime p) ∧
      ∀ m : ℕ, Prescribed S u m ↔ AtUnits S hS v m := by
  have hr (p : ℕ) (hp : p ∈ S) : letI : Fact p.Prime := ⟨hS p hp⟩
      ∃ n : ℕ, n.Coprime p ∧ PadicClass (n : ℤ_[p]) (v p hp) := by
    let _ : Fact p.Prime := ⟨hS p hp⟩
    exact PadicClass.representative (v p hp)
  let u (p : ℕ) := if hp : p ∈ S then (hr p hp).choose else 1
  have hu (p : ℕ) (hp : p ∈ S) : (u p).Coprime p := by
    simp only [u, dite_eq_left hp]
    exact (hr p hp).choose_spec.1
  refine ⟨u, hu, fun m => ?_⟩
  rw [prescribed_iff_padic S h2 hS u hu, AtUnits]
  refine forall_congr' (fun p => forall_congr' (fun hp => ?_))
  let _ : Fact p.Prime := ⟨hS p hp⟩
  simp only [u, dite_eq_left hp]
  exact PadicClass.congr_right (hr p hp).choose_spec.2

#print axioms PadicClass
#print axioms PadicClass.isUnit
#print axioms PadicClass.symm
#print axioms PadicClass.trans
#print axioms PadicClass.congr_right
#print axioms PadicClass.field_iff
#print axioms PadicClass.odd
#print axioms PadicClass.two
#print axioms PadicClass.representative
#print axioms PadicClass.nat_iff
#print axioms prescribed_iff_padic
#print axioms PadicUnits
#print axioms AtUnits
#print axioms exists_padic_representatives

end PrimeTwists.Seed
