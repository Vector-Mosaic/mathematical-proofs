module

public import Mathlib
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

@[expose] public section

/-!
# Rational endomorphisms of elliptic curves

The multiplier of the invariant differential is rational and detects
the endomorphism in characteristic zero. Clearing its denominator puts
a nonzero multiple of the endomorphism in the image of the integers.
Saturation follows from the monic endomorphism equation. All statements
concern morphisms defined over the indicated base field.
-/

noncomputable section

namespace PrimeTwists.Tate

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

/-- A nonzero difference is a separable isogeny in characteristic
zero. Its pullback of the invariant differential cannot vanish. -/
theorem pullbackInjective {F : Type*} [Field F] [CharZero F]
    (E E' : WeierstrassCurve F) [E.IsElliptic] [E'.IsElliptic] :
    Function.Injective fun f : Hom E.toAffine E'.toAffine =>
      f.pullbackDifferential (invariantDifferential E'.toAffine) := by
  intro f g h
  by_contra hne
  have hd := sub_ne_zero.mpr hne
  have hz := (isSeparable_iff_pullbackDifferential_ne_zero (Hom.toIsogeny hd)).mp inferInstance
  rw [← Hom.pullbackDifferential_ofIsogeny, Hom.ofIsogeny_toIsogeny,
    Hom.pullbackDifferential_sub_invariantDifferential] at hz
  exact hz (sub_eq_zero.mpr h)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- Clear the denominator of the differential multiplier. -/
theorem multiple_eq_num (f : Hom E.toAffine E.toAffine) (c : ℚ)
    (hc : f.pullbackDifferential (invariantDifferential E.toAffine) =
      c • invariantDifferential E.toAffine) :
    (c.den : ℤ) • f = c.num • Hom.id E.toAffine := by
  apply pullbackInjective E E
  dsimp only
  rw [Hom.pullbackDifferential_zsmul_invariantDifferential, hc,
    Hom.pullbackDifferential_zsmul_id_invariantDifferential,
    ← Int.cast_smul_eq_zsmul ℚ, ← mul_smul, Int.cast_natCast, Rat.den_mul_eq_num,
    Int.cast_smul_eq_zsmul]

/-- Every endomorphism **defined over the rationals** is an integer
multiplication, also when the geometric endomorphism ring is larger. -/
theorem endomorphisms :
    Function.Bijective (Int.castRingHom (Hom E.toAffine E.toAffine)) := by
  refine ⟨Int.cast_injective, fun f => ?_⟩
  obtain ⟨c, hc, _⟩ := Hom.existsUnique_pullbackDifferential_invariantDifferential_eq_smul f
  have hd : (c.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr c.den_ne_zero
  apply Hom.mem_range_of_zsmul_mem_range
    (ι := Int.castRingHom (Hom E.toAffine E.toAffine)) Int.cast_injective hd
  refine ⟨c.num, ?_⟩
  rw [multiple_eq_num E f c hc, ← Hom.one_def, zsmul_eq_mul, mul_one]
  rfl

/-- The canonical ring isomorphism is integer multiplication. -/
def endEquiv : ℤ ≃+* Hom E.toAffine E.toAffine :=
  RingEquiv.ofBijective _ (endomorphisms E)

theorem endEquiv_apply (n : ℤ) : endEquiv E n = n • Hom.id E.toAffine := by
  rw [← Hom.one_def, zsmul_eq_mul, mul_one]
  rfl

#print axioms pullbackInjective
#print axioms multiple_eq_num
#print axioms endomorphisms
#print axioms endEquiv
#print axioms endEquiv_apply

end PrimeTwists.Tate
