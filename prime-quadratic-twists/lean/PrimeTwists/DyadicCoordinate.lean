module

public import PrimeTwists.OrientationCube

@[expose] public section

/-!
# The extra dyadic digit of a lattice coordinate

A level action on a cyclic subgroup of order 2^e gives a scalar modulo 2^e.
For an endomorphism a·1 + 2y, lifting the scalar of y and doubling it
before adding a yields a well-defined value modulo 2^(e+1). This lift
is additive and gives the orientation label on vectors of the form 2y − 1.
-/

noncomputable section

namespace PrimeTwists.DyadicCoordinate

open Orientations OrientationCube

/-- Multiplication by two after lifting to the next modulus. The product
is independent of the lift. -/
def double (e : ℕ) : ZMod (2 ^ e) →+ ZMod (2 ^ (e + 1)) :=
  ZMod.lift _ ⟨(2 : ℕ) • Int.castAddHom _, by
    change (2 : ℕ) • (((2 ^ e : ℕ) : ℤ) : ZMod (2 ^ (e + 1))) = 0
    rw [nsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]⟩

@[simp] theorem double_intCast (e : ℕ) (a : ℤ) :
    double e (a : ZMod (2 ^ e)) = 2 * (a : ZMod (2 ^ (e + 1))) := by
  rw [double, ZMod.lift_coe]
  change (2 : ℕ) • (a : ZMod (2 ^ (e + 1))) = _
  rw [nsmul_eq_mul, Nat.cast_ofNat]

theorem double_eq (e : ℕ) (u : ZMod (2 ^ e)) :
    double e u = 2 * (u.val : ZMod (2 ^ (e + 1))) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using double_intCast e u.val

variable {N R : Type*} [AddCommGroup N] [AddCommGroup R] [IsAddTorsionFree R]
    {e : ℕ} (he : 1 ≤ e) (one : R) (ι : N →+ R)
    (h : ∀ x, ∃ (a : ℤ) (y : R), ι x = a • one + (2 : ℕ) • y)
    (φ : R →+ ZMod (2 ^ e)) (hφ : φ one = 1)

include he hφ in
/-- Two presentations have scalar parts of the same parity. Their
difference divided by two gives exactly the change in the second part. -/
private theorem independent {a b : ℤ} {y z : R}
    (hEq : a • one + (2 : ℕ) • y = b • one + (2 : ℕ) • z) :
    (a : ZMod (2 ^ (e + 1))) + double e (φ y) = b + double e (φ z) := by
  let π := ZMod.castHom (dvd_pow_self 2 (Nat.ne_of_gt he)) (ZMod 2)
  have hπ := congrArg π (congrArg φ hEq)
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp only [map_add, map_zsmul, map_nsmul, hφ, zsmul_eq_mul, nsmul_eq_mul,
    map_mul, map_ofNat, map_intCast, Nat.cast_ofNat, h2, zero_mul,
    add_zero, mul_one] at hπ
  obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp ((ZMod.intCast_eq_intCast_iff a b 2).mp hπ)
  have hy : y = k • one + z := by
    apply eq_of_nsmul_eq_nsmul_of_addCommute (by decide : (2 : ℕ) ≠ 0) (AddCommute.all _ _)
    apply add_left_cancel (a := a • one)
    rw [hEq, add_smul, mul_smul, smul_add, add_assoc, Nat.cast_ofNat, two_zsmul, two_nsmul (k • one)]
  rw [hy, map_add, map_zsmul, hφ, zsmul_eq_mul, mul_one, map_add, double_intCast,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat, add_assoc]

include he h hφ in
theorem exists_map :
    ∃ f : N →+ ZMod (2 ^ (e + 1)), ∀ (x : N) (a : ℤ) (y : R),
      ι x = a • one + (2 : ℕ) • y → f x = a + double e (φ y) := by
  choose a y ha using h
  let f (x : N) := (a x : ZMod (2 ^ (e + 1))) + double e (φ (y x))
  have hf (x : N) (b : ℤ) (z : R) (hx : ι x = b • one + (2 : ℕ) • z) :
      f x = b + double e (φ z) :=
    independent he one φ hφ ((ha x).symm.trans hx)
  refine ⟨{ toFun := f, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · rw [hf 0 0 0 (by simp)]
    simp
  · intro x x'
    have hxx' : ι (x + x') = (a x + a x') • one + (2 : ℕ) • (y x + y x') := by
      rw [map_add, ha, ha, add_smul, smul_add, add_add_add_comm]
    rw [hf _ _ _ hxx', Int.cast_add, map_add, map_add, add_add_add_comm]

/-- The additive dyadic coordinate on the whole lattice. -/
def r : N →+ ZMod (2 ^ (e + 1)) :=
  (exists_map he one ι h φ hφ).choose

/-- The defining formula holds for every presentation, regardless of
the choices used to define the homomorphism. -/
theorem r_apply {x : N} {a : ℤ} {y : R} (hx : ι x = a • one + (2 : ℕ) • y) :
    r he one ι h φ hφ x = a + double e (φ y) :=
  (exists_map he one ι h φ hφ).choose_spec x a y hx

theorem r_apply_val {x : N} {a : ℤ} {y : R} (hx : ι x = a • one + (2 : ℕ) • y) :
    r he one ι h φ hφ x = a + 2 * ((φ y).val : ZMod (2 ^ (e + 1))) := by
  rw [r_apply he one ι h φ hφ hx, double_eq]

theorem r_apply_lift {x : N} {a t : ℤ} {y : R} (hx : ι x = a • one + (2 : ℕ) • y)
    (ht : (t : ZMod (2 ^ e)) = φ y) :
    r he one ι h φ hφ x = a + 2 * (t : ZMod (2 ^ (e + 1))) := by
  rw [r_apply he one ι h φ hφ hx, ← ht, double_intCast]

theorem r_label {x : N} {y : R} {t : ℤ} (hx : ι x = -one + (2 : ℕ) • y)
    (ht : (t : ZMod (2 ^ e)) = φ y) :
    r he one ι h φ hφ x = (label t : ZMod (2 ^ (e + 1))) := by
  have hx' : ι x = (-1 : ℤ) • one + (2 : ℕ) • y := by simpa using hx
  rw [r_apply_lift he one ι h φ hφ hx' ht, label, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, sub_eq_add_neg]
  exact add_comm _ _

theorem r_unit {x : N} {y : R} (hx : ι x = -one + (2 : ℕ) • y) :
    IsUnit (r he one ι h φ hφ x) := by
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (φ y)
  rw [r_label he one ι h φ hφ hx ht]
  exact unit_at_power Nat.prime_two _ _ (by unfold label; omega)

include h in
omit [IsAddTorsionFree R] in
/-- An endomorphism of the form a·1 + 2y outside 2R has odd a.
Adding the identity therefore gives a multiple of two. -/
theorem exists_half {x : N} (hx : ∀ z : R, ι x ≠ (2 : ℕ) • z) :
    ∃ y : R, ι x = -one + (2 : ℕ) • y := by
  obtain ⟨a, y, ha⟩ := h x
  rcases Int.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exfalso
    apply hx (t • one + y)
    rw [ha, add_smul, smul_add, two_nsmul (t • one)]
  · refine ⟨(t + 1) • one + y, ?_⟩
    rw [ha, add_smul, mul_smul, two_zsmul, one_zsmul, smul_add, add_smul, one_zsmul,
      two_nsmul (t • one + one)]
    abel

theorem r_unit_of_not_even {x : N} (hx : ∀ z : R, ι x ≠ (2 : ℕ) • z) :
    IsUnit (r he one ι h φ hφ x) := by
  obtain ⟨_, hy⟩ := exists_half one ι h hx
  exact r_unit he one ι h φ hφ hy

/-- Reducing the extra digit recovers the original action on the
cyclic subgroup for every lattice vector. -/
theorem r_reduce (x : N) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ e)) (ZMod (2 ^ e)) (r he one ι h φ hφ x) =
      φ (ι x) := by
  obtain ⟨a, y, hx⟩ := h x
  rw [r_apply_val he one ι h φ hφ hx, hx, map_add, map_intCast, map_mul, map_ofNat,
    map_natCast, ZMod.natCast_zmod_val, map_add, map_zsmul, hφ, zsmul_eq_mul, mul_one,
    map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

/-- On vectors admitting a half of one plus the vector, the extra
digit retains precisely the scalar of that half at the original level. -/
theorem r_eq_iff {x x' : N} {y y' : R} (hx : ι x = -one + (2 : ℕ) • y)
    (hx' : ι x' = -one + (2 : ℕ) • y') :
    r he one ι h φ hφ x = r he one ι h φ hφ x' ↔ φ y = φ y' := by
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (φ y)
  obtain ⟨t', ht'⟩ := ZMod.intCast_surjective (φ y')
  rw [r_label he one ι h φ hφ hx ht, r_label he one ι h φ hφ hx' ht',
    ← ht, ← ht', ZMod.intCast_eq_intCast_iff, ZMod.intCast_eq_intCast_iff,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact dyadic_label_iff e t t'

/-- The polynomial relation at the subgroup level gives the level
condition on a unit whose value is this coordinate. -/
theorem r_levelChoice {x : N} {y : R} {c : ℤ} (hx : ι x = -one + (2 : ℕ) • y)
    (hc : (φ y) ^ 2 - φ y + (c : ZMod (2 ^ e)) = 0)
    {u : (ZMod (2 ^ (e + 1)))ˣ} (hu : (u : ZMod (2 ^ (e + 1))) = r he one ι h φ hφ x) :
    LevelChoice ((2 : ℤ) ^ e) c u := by
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (φ y)
  refine ⟨t, ?_, ((r_label he one ι h φ hφ hx ht).symm.trans hu.symm)⟩
  have hpoly : (generatorPolynomial c t : ZMod (2 ^ e)) = 0 := by
    rw [generatorPolynomial, Int.cast_add, Int.cast_sub, Int.cast_pow, ht]
    exact hc
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hpoly

#print axioms r
#print axioms r_apply_val
#print axioms r_reduce
#print axioms r_eq_iff
#print axioms r_levelChoice
#print axioms r_apply
#print axioms r_apply_lift
#print axioms r_label
#print axioms r_unit
#print axioms exists_half
#print axioms r_unit_of_not_even
#print axioms double
#print axioms double_intCast
#print axioms double_eq

end PrimeTwists.DyadicCoordinate

end
