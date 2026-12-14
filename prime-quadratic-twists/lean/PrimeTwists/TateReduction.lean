module

public import PrimeTwists.TateReductionBasic

@[expose] public section

/-!
# Equivariant specialization

The special fibre is given as the base change of an equation over the
finite ground field. The reduction of a rational point is defined over
that field by Frobenius fixedness.
-/

noncomputable section

namespace PrimeTwists.TateReduction

open scoped Classical WeierstrassCurve
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Kummer Tate

section Specialization

variable (E : WeierstrassCurve ℚ) {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation K Γ₀) [WeierstrassCurve.IsIntegral v.valuationSubring (E⁄K)]
  [(integralModel v.valuationSubring (E⁄K)).IsElliptic]


variable {F : Type*} [Field F] [Algebra F (ResidueField v.valuationSubring)] (C : WeierstrassCurve F)
  (hC : (integralModel v.valuationSubring (E⁄K)).map (residue v.valuationSubring) =
    C.baseChange (ResidueField v.valuationSubring))

/-- Reduction at the valuation, followed by the identification of the
special fibre with the base change of `C`. -/
def reduce : Points E →+ (C⁄(ResidueField v.valuationSubring)).toAffine.Point :=
  (AddEquiv.cast (M := fun W : WeierstrassCurve (ResidueField v.valuationSubring) => W.toAffine.Point) hC).toAddMonoidHom.comp
    (Point.reductionHom v)

/-- Changing the description of the special fibre preserves point order. -/
theorem reduce_order (x : Points E) :
    addOrderOf (reduce E v C hC x) = addOrderOf (Point.reductionHom v x) := by
  let e := AddEquiv.cast (M := fun W : WeierstrassCurve (ResidueField v.valuationSubring) => W.toAffine.Point) hC
  exact addOrderOf_injective e.toAddMonoidHom e.injective (Point.reductionHom v x)

theorem reduce_injective_torsion (h2 : (2 : (ResidueField v.valuationSubring)) ≠ 0) (j : ℕ) (x : Points E)
    (hx : (2 ^ j : ℕ) • x = 0) (hr : reduce E v C hC x = 0) : x = 0 := by
  let e := AddEquiv.cast (M := fun W : WeierstrassCurve (ResidueField v.valuationSubring) => W.toAffine.Point) hC
  apply reduction_kernel_two_pow v (two_unit v h2) j x hx
  apply e.injective
  rw [map_zero]
  exact hr

variable [E.IsElliptic] [C.IsElliptic]

theorem reduce_surjective_torsion (h2 : (2 : (ResidueField v.valuationSubring)) ≠ 0) (j : ℕ)
    (y : (C⁄(ResidueField v.valuationSubring)).toAffine.Point) (hy : (2 ^ j : ℕ) • y = 0) :
    ∃ x : Points E, (2 ^ j : ℕ) • x = 0 ∧ reduce E v C hC x = y := by
  have : IsAlgClosed (ResidueField v.valuationSubring) := residue_closed v
  exact torsion_surjective (W := E⁄K) (W' := C⁄(ResidueField v.valuationSubring))
    (by norm_num) h2 (reduce E v C hC) j (reduce_injective_torsion E v C hC h2 j) y hy

variable [Fintype F] [DecidableEq F]
  (g : GQ) (hg : ∀ x, v x ≤ 1 → v (g x - x ^ Fintype.card F) < 1)

omit [E.IsElliptic] [C.IsElliptic] [DecidableEq F] in
include hg hC in
theorem reduce_equivariant (x : Points E) :
    Point.map (FiniteField.frobeniusAlgHom F (ResidueField v.valuationSubring)) (reduce E v C hC x) =
      reduce E v C hC (act E g x) :=
  (Point.cast_reductionHom_map_eq_map_frobeniusAlgHom v
    (W := E) (C := C) hC (τ := g.toAlgHom) hg x).symm

omit [E.IsElliptic] [C.IsElliptic] in
include hg hC in
theorem rational_lift (R : E.toAffine.Point) :
    ∃ Rbar : C.toAffine.Point, Point.baseChange (W' := C) F (ResidueField v.valuationSubring) Rbar =
      reduce E v C hC (rational E R) := by
  apply (Point.map_frobeniusAlgHom_eq_self_iff_mem_range_baseChange C _).mp
  rw [reduce_equivariant E v C hC g hg, act_rational]

/-- Reduction of a rational point into the finite group over `F`. -/
def reduced (R : E.toAffine.Point) : C.toAffine.Point :=
  (rational_lift E v C hC g hg R).choose

omit [E.IsElliptic] [C.IsElliptic] in
theorem reduced_spec (R : E.toAffine.Point) :
    Point.baseChange (W' := C) F (ResidueField v.valuationSubring) (reduced E v C hC g hg R) =
      reduce E v C hC (rational E R) :=
  (rational_lift E v C hC g hg R).choose_spec

/-- The specialization input for the Kummer detector, with both point
groups, the embedding and the arithmetic Frobenius made explicit. -/
def goodReduction (h2 : (2 : (ResidueField v.valuationSubring)) ≠ 0) (R : E.toAffine.Point) :
    (tower E R).GoodReduction g (reduced E v C hC g hg R) (C⁄(ResidueField v.valuationSubring)).toAffine.Point :=
  letI : IsAlgClosed (ResidueField v.valuationSubring) := residue_closed v
  { r := reduce E v C hC
    emb := Point.baseChange (W' := C) F (ResidueField v.valuationSubring)
    inj := Point.map_injective (W' := C) (Algebra.ofId F (ResidueField v.valuationSubring))
    frob := frobeniusPoints C
    rational := frobeniusPoints_fixed C
    point := (reduced_spec E v C hC g hg R).symm
    equivariant := fun x => (frobeniusPoints_apply C _).trans (reduce_equivariant E v C hC g hg x)
    injective_torsion := reduce_injective_torsion E v C hC h2
    surjective_torsion := reduce_surjective_torsion E v C hC h2 }

end Specialization

#print axioms reduce
#print axioms reduce_order
#print axioms reduce_injective_torsion
#print axioms reduce_surjective_torsion
#print axioms reduce_equivariant
#print axioms rational_lift
#print axioms reduced_spec
#print axioms goodReduction

end PrimeTwists.TateReduction
