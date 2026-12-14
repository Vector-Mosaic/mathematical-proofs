module

public import PrimeTwists.IsogenyTwoCoordinates

@[expose] public section

/-!
# The pointed degree-two quotient morphism

The short model here is allowed to have a nonzero quadratic coefficient.
Both the model and the resulting morphism are transported along field maps.
-/

noncomputable section
namespace PrimeTwists.IsogenyTwo

open scoped Classical WeierstrassCurve
open WeierstrassCurve.Affine TauCeti

variable {F : Type*} [Field F] {W V : WeierstrassCurve.Affine F} {a b : F}

/-- A coefficient condition that survives extension of the base field. -/
structure Model (W : WeierstrassCurve.Affine F) (a b : F) : Prop where
  a₁ : W.a₁ = 0
  a₂ : W.a₂ = a
  a₃ : W.a₃ = 0
  a₄ : W.a₄ = b
  a₆ : W.a₆ = 0

theorem Model.map (h : Model W a b) {L : Type*} [Field L] (f : F →+* L) :
    Model (W.map f) (f a) (f b) := by
  constructor <;> simp [h.a₁, h.a₂, h.a₃, h.a₄, h.a₆]

theorem Model.map_target (h : Model V (-2 * a) (a ^ 2 - 4 * b))
    {L : Type*} [Field L] (f : F →+* L) :
    Model (V.map f) (-2 * f a) (f a ^ 2 - 4 * f b) := by
  simpa [map_ofNat] using h.map f

theorem Model.equation_iff (h : Model W a b) {x y : F} :
    W.Equation x y ↔ y ^ 2 = x ^ 3 + a * x ^ 2 + b * x := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [h.a₁, h.a₂, h.a₃, h.a₄, h.a₆]

theorem genericX_ne (W : WeierstrassCurve.Affine F) : W.genericX ≠ 0 := by
  have hp : 1 < W.infinityPlace W.genericX := by
    rw [genericX_eq_algebraMap]
    exact one_lt_infinityPlace_X W
  intro h
  simp [h] at hp

variable (hW : Model W a b) (hV : Model V (-2 * a) (a ^ 2 - 4 * b))

include hW hV in
theorem nonsingular_XY [V.IsElliptic] {x y : F} (h : W.Equation x y) (hx : x ≠ 0) :
    V.Nonsingular (X a b x) (Y b x y) := by
  rw [← equation_iff_nonsingular, hV.equation_iff]
  exact equation_XY hx (hW.equation_iff.mp h)

variable [V.IsElliptic]

def genericImage (hW : Model W a b) (hV : Model V (-2 * a) (a ^ 2 - 4 * b)) : V.polePoints (Place.infinity W) := by
  let j := algebraMap F W.FunctionField
  refine ⟨Point.some _ _ (nonsingular_XY (hW.map j) (hV.map_target j)
    W.equation_genericX_genericY (genericX_ne W)), ?_⟩
  erw [mem_polePoints_iff, Point.xCoord_some]
  right
  apply pole_at_infinity (Place.infinity W).valuation a b
  rw [Place.valuation_infinity, genericX_eq_algebraMap]
  exact one_lt_infinityPlace_X W

/-- The rational pointed morphism associated with the generic image. -/
def quotient (hW : Model W a b) (hV : Model V (-2 * a) (a ^ 2 - 4 * b)) : Isogeny.Hom W V := Isogeny.Hom.ofPolePoint (genericImage hW hV)

include hW hV in
theorem quotient_ne_zero : quotient hW hV ≠ 0 := by
  intro h
  have he := Isogeny.Hom.tautologicalPoint_eq_zero_iff.mpr h
  rw [quotient, Isogeny.Hom.tautologicalPoint_ofPolePoint] at he
  exact Point.some_ne_zero _ he

/-- The explicit morphism is the base change of the one over the ground
field. This compares the generic coordinates before evaluating at points. -/
theorem quotient_map {L : Type*} [Field L] (f : F →+* L) :
    (quotient hW hV).map f = quotient (hW.map f) (hV.map_target f) := by
  apply Isogeny.Hom.ext_tautologicalPoint
  rw [Isogeny.Hom.tautologicalPoint_map, quotient, quotient,
    Isogeny.Hom.tautologicalPoint_ofPolePoint, Isogeny.Hom.tautologicalPoint_ofPolePoint]
  unfold genericImage
  erw [Point.mapAlong_some, AddEquiv.cast_apply,
    Point.cast_some (FunctionField.map_map_algebraMap W f V), Point.some.injEq]
  simp only [X, Y, map_add, map_mul, map_div₀, map_pow, map_sub, map_one,
    FunctionField.map_genericX, FunctionField.map_genericY, FunctionField.map_algebraMap,
    and_self]

variable [W.IsElliptic] [DecidableEq F]

/-- Evaluation at any point away from the kernel. -/
theorem quotient_some {x y : F} (h : W.Nonsingular x y) (hx : x ≠ 0) :
    (quotient hW hV).pointMapHom (Point.some x y h) =
      Point.some _ _ (nonsingular_XY hW hV h.1 hx) := by
  rw [Isogeny.Hom.pointMapHom_apply, Isogeny.Hom.pointMap_eq_iff, quotient,
    Isogeny.Hom.tautologicalPoint_ofPolePoint, Point.equivBaseChangeSelf_some,
    coe_pointEquivDegreeOnePlace_some]
  unfold genericImage
  erw [some_sub_baseChange_mem_polePoints_iff]
  exact Near.coordinates (valuation_pointPlace_genericX_sub_lt_one W h.1)
    (valuation_pointPlace_genericY_sub_lt_one W h.1) hx a b

/-- The origin has a pole in the first coordinate, so maps to infinity. -/
theorem quotient_origin (hb : b ≠ 0) (h : W.Nonsingular 0 0) :
    (quotient hW hV).pointMapHom (Point.some 0 0 h) = 0 := by
  rw [Isogeny.Hom.pointMapHom_apply, Isogeny.Hom.pointMap_eq_iff, quotient,
    Isogeny.Hom.tautologicalPoint_ofPolePoint, map_zero, map_zero, sub_zero,
    coe_pointEquivDegreeOnePlace_some, mem_polePoints_iff]
  right
  unfold genericImage
  erw [Point.xCoord_some]
  apply pole_at_origin _ a b hb (genericX_ne W)
  simpa only [map_zero, sub_zero] using valuation_pointPlace_genericX_sub_lt_one W h.1

#print axioms quotient_ne_zero
#print axioms quotient_map
#print axioms quotient_some
#print axioms quotient_origin

end PrimeTwists.IsogenyTwo
