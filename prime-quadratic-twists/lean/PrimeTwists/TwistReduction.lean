module

public import PrimeTwists.TwistDescent
public import PrimeTwists.TateReduction

@[expose] public section

/-!
# Twisting and reduction of geometric points

For a unit twist parameter, the change of variables scales the x-coordinate by a unit.
At a common place of good reduction, the two reduction kernels therefore correspond.
Testing all multiples of a point compares the orders in the two different residue curves.
-/

noncomputable section

open scoped Classical WeierstrassCurve
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

namespace PrimeTwists.TateReduction

open Tate

/-- Reducing a rational point gives the same order over the finite ground field
as over the geometric residue field. -/
theorem reduced_order (E : WeierstrassCurve ℚ) {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) [WeierstrassCurve.IsIntegral v.valuationSubring (E⁄K)]
    [(integralModel v.valuationSubring (E⁄K)).IsElliptic]
    {F : Type*} [Field F] [Algebra F (ResidueField v.valuationSubring)]
    (C : WeierstrassCurve F)
    (hC : (integralModel v.valuationSubring (E⁄K)).map (residue v.valuationSubring) =
      C.baseChange (ResidueField v.valuationSubring))
    [Fintype F] [DecidableEq F]
    (g : GQ) (hg : ∀ x, v x ≤ 1 → v (g x - x ^ Fintype.card F) < 1) (R : E.toAffine.Point) :
    addOrderOf (reduced E v C hC g hg R) = addOrderOf (reduce E v C hC (rational E R)) := by
  rw [← reduced_spec E v C hC g hg]
  exact (addOrderOf_injective (Point.baseChange (W' := C) F (ResidueField v.valuationSubring))
    (Point.map_injective (W' := C) (Algebra.ofId F (ResidueField v.valuationSubring))) _).symm

#print axioms reduced_order

end PrimeTwists.TateReduction

namespace PrimeTwists.Tate

variable (B : ShortCurve) {d : ℤ} (hd : (d : ℚ) ≠ 0) (q : QuadraticAction d)
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

/-- The x-coordinate has unchanged valuation under twisting by a unit. -/
theorem twist_xCoord_valuation (hv : v (d : K) = 1) (P : Points (B.twist d hd).model) :
    v (twistEquiv B hd q P).xCoord = v P.xCoord := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def, map_zero, Point.xCoord_zero, Point.xCoord_zero]
  rw [twistEquiv_some, Point.xCoord_some, Point.xCoord_some, inv_pow, q.square,
    map_mul, map_inv₀, hv, inv_one, one_mul]

variable [WeierstrassCurve.IsIntegral v.valuationSubring (B.model⁄K)]
  [(integralModel v.valuationSubring (B.model⁄K)).IsElliptic]
  [WeierstrassCurve.IsIntegral v.valuationSubring ((B.twist d hd).model⁄K)]
  [(integralModel v.valuationSubring ((B.twist d hd).model⁄K)).IsElliptic]

/-- The twisting isomorphism identifies the kernels of good reduction. -/
theorem twist_reduction_zero_iff (hv : v (d : K) = 1) (P : Points (B.twist d hd).model) :
    Point.reductionHom v (twistEquiv B hd q P) = 0 ↔ Point.reductionHom v P = 0 := by
  rw [Point.reductionHom_eq_zero_iff, Point.reductionHom_eq_zero_iff,
    twist_xCoord_valuation B hd q v hv, map_eq_zero_iff _ (twistEquiv B hd q).injective]

/-- Corresponding geometric points have the same order after reduction. -/
theorem twist_reduction_order (hv : v (d : K) = 1) (P : Points (B.twist d hd).model) :
    addOrderOf (Point.reductionHom v (twistEquiv B hd q P)) =
      addOrderOf (Point.reductionHom v P) := by
  have h (n : ℕ) : n • Point.reductionHom v (twistEquiv B hd q P) = 0 ↔
      n • Point.reductionHom v P = 0 := by
    simpa only [map_nsmul] using twist_reduction_zero_iff B hd q v hv (n • P)
  exact Nat.dvd_antisymm
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((h _).mpr (addOrderOf_nsmul_eq_zero _)))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((h _).mp (addOrderOf_nsmul_eq_zero _)))

open TateReduction

variable (hv : v (d : K) = 1) {F : Type*} [Field F] [Algebra F (ResidueField v.valuationSubring)]
  (C : WeierstrassCurve F)
  (hC : (integralModel v.valuationSubring (B.model⁄K)).map (residue v.valuationSubring) =
    C.baseChange (ResidueField v.valuationSubring))
  (C' : WeierstrassCurve F)
  (hC' : (integralModel v.valuationSubring ((B.twist d hd).model⁄K)).map
    (residue v.valuationSubring) = C'.baseChange (ResidueField v.valuationSubring))

include hv

/-- The order comparison with both special fibres identified over the ground field. -/
theorem twist_reduce_order (P : Points (B.twist d hd).model) :
    addOrderOf (reduce B.model v C hC (twistEquiv B hd q P)) =
      addOrderOf (reduce (B.twist d hd).model v C' hC' P) := by
  rw [reduce_order, reduce_order, twist_reduction_order B hd q v hv]

/-- For a rational point on the twist, the order on the fixed geometric curve
equals its order in the finite group on the reduced twist. -/
theorem twist_reduced_order [Fintype F] [DecidableEq F] (g : GQ)
    (hg : ∀ x, v x ≤ 1 → v (g x - x ^ Fintype.card F) < 1)
    (R : (B.twist d hd).model.toAffine.Point) :
    addOrderOf (reduce B.model v C hC (twistEquiv B hd q (rational _ R))) =
      addOrderOf (reduced (B.twist d hd).model v C' hC' g hg R) := by
  rw [reduced_order, twist_reduce_order B hd q v hv C hC C' hC']

#print axioms twist_xCoord_valuation
#print axioms twist_reduction_zero_iff
#print axioms twist_reduction_order
#print axioms twist_reduce_order
#print axioms twist_reduced_order

end PrimeTwists.Tate

end
