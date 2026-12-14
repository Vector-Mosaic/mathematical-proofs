import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Class
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction

/-!
# The principal divisor of a vertical line

The affine computation uses the product of the two point ideals, including when
the two points coincide. The remaining place is the double pole at infinity.
-/

noncomputable section
namespace PrimeTwists.Descent.KernelProduct

open TauCeti AlgebraicGeometry WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain

variable {k : Type} [Field k] {W : WeierstrassCurve.Affine k} [W.IsElliptic]

def vertical (U : W.Point) : W.FunctionFieldˣ :=
  Units.mk0 (W.genericX - algebraMap k W.FunctionField U.xCoord)
    (sub_ne_zero.mpr (W.genericX_ne_algebraMap U.xCoord))

omit [W.IsElliptic] in
theorem vertical_val (U : W.Point) :
    (vertical U : W.FunctionField) = W.genericX - algebraMap k W.FunctionField U.xCoord := rfl

private theorem finite_chart {x y : k} (h : W.Nonsingular x y) :
    Divisor.restrict W.CoordinateRing (Divisor.principal W.isFunctionField
      (vertical (Point.some x y h))) =
    WeilDivisor.ofPoint (CoordinateRing.pointPlace ((nonsingular_neg x y).mpr h).1) +
    WeilDivisor.ofPoint (CoordinateRing.pointPlace h.1) := by
  rw [Divisor.restrict_principal, ← WeilDivisor.fractionalIdealDivisor_toPrincipalIdeal,
    ← WeilDivisor.fractionalIdealDivisor_asIdeal (K := W.FunctionField),
    ← WeilDivisor.fractionalIdealDivisor_asIdeal (K := W.FunctionField), ← map_add]
  apply congrArg
  apply Additive.toMul.injective
  apply Units.ext
  rw [toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul, Units.val_mul, Units.val_mk0,
    Units.val_mk0, coe_toPrincipalIdeal, vertical_val, Point.xCoord_some,
    CoordinateRing.pointPlace_asIdeal, CoordinateRing.pointPlace_asIdeal,
    ← FractionalIdeal.coeIdeal_mul, CoordinateRing.XYIdeal_neg_mul h, CoordinateRing.XIdeal,
    FractionalIdeal.coeIdeal_span_singleton, algebraMap_XClass]

omit [W.IsElliptic] in
private theorem infinity (U : W.Point) :
    (Place.infinity W).ord (vertical U : W.FunctionField) = -2 := by
  have hx : 1 < W.infinityPlace W.genericX := by rw [infinityPlace_genericX]; simp
  rw [Place.ord_def, Place.valuation_infinity, vertical_val, Valuation.map_sub_eq_of_lt_left _
    ((Valuation.IsTrivialOn.valuation_algebraMap_le_one W.infinityPlace U.xCoord).trans_lt hx),
    infinityPlace_genericX, WithZero.log_exp]

variable [DecidableEq k]

def atom (U : W.Point) : Divisor k W.FunctionField :=
  WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace U).1

theorem principal_vertical {U : W.Point} (hU : U ≠ 0) :
    Divisor.principal W.isFunctionField (vertical U) =
      (atom U - atom (0 : W.Point)) + (atom (-U) - atom (0 : W.Point)) := by
  have hsingle := W.setOf_exists_notMem_integers_eq_singleton_infinity
  have hinf : ∃ r : W.CoordinateRing,
      algebraMap W.CoordinateRing W.FunctionField r ∉ (Place.infinity W).integers :=
    (Set.ext_iff.mp hsingle (Place.infinity W)).mpr rfl
  have hfin : Divisor.restrict W.CoordinateRing
      (Divisor.principal W.isFunctionField (vertical U)) =
      Divisor.restrict W.CoordinateRing
        ((atom U - atom (0 : W.Point)) + (atom (-U) - atom (0 : W.Point))) := by
    rcases U with _ | ⟨x,y,h⟩
    · exact (hU rfl).elim
    simp only [atom, Point.neg_some, coe_pointEquivDegreeOnePlace_some,
      Point.zero_def, coe_pointEquivDegreeOnePlace_zero, map_add, map_sub,
      Divisor.restrict_ofPoint_ofPrime, Divisor.restrict_ofPoint_of_exists_notMem_integers hinf,
      sub_zero]
    exact (finite_chart h).trans (add_comm _ _)
  have hn (P : W.Point) (hP : P ≠ 0) :
      (W.pointEquivDegreeOnePlace 0).1 ≠ (W.pointEquivDegreeOnePlace P).1 :=
    fun h ↦ hP ((W.pointEquivDegreeOnePlace.injective (Subtype.ext h)).symm)
  ext v
  by_cases hv : v = Place.infinity W
  · subst v
    rw [Divisor.coeff_principal, infinity]
    rw [← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def]
    simp only [atom, WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne (hn U hU),
      WeilDivisor.coeff_ofPoint_of_ne (hn (-U) (neg_ne_zero.mpr hU)),
      WeilDivisor.coeff_ofPoint_self]
    norm_num
  · have hv' : v ∈ Set.range (Place.ofPrime (R := W.CoordinateRing) k W.FunctionField) := by
      by_contra hn
      rw [← Set.mem_compl_iff, Place.compl_range_ofPrime, hsingle] at hn
      exact hv hn
    obtain ⟨p, rfl⟩ := hv'
    exact congrArg (fun D ↦ WeilDivisor.coeff D p) hfin

end PrimeTwists.Descent.KernelProduct
