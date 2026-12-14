module

public import PrimeTwists.TateReductionBasic

@[expose] public section

/-!
# Finiteness of the subgroup fixed by the square of Frobenius

The first coordinate of the projective x-representative of a fixed
point is a root of X^(q²) - X, including the value 1 at infinity.
Each fibre of this coordinate on the curve is finite.
-/

noncomputable section

namespace PrimeTwists.TateReduction

open scoped Classical WeierstrassCurve
open WeierstrassCurve.Affine Polynomial

variable {F : Type*} [Field F] [Fintype F] (C : WeierstrassCurve F)
  (k : Type*) [Field k] [Algebra F k] [IsAlgClosed k]

/-- The subgroup of geometric points fixed by two successive applications
of the arithmetic Frobenius of the ground field. -/
def squareFixed : AddSubgroup (C⁄k).toAffine.Point :=
  let φ := (frobeniusPoints (k := k) C).toAddMonoidHom
  (φ.comp φ).eqLocus (AddMonoidHom.id _)

theorem mem_squareFixed_iff (P : (C⁄k).toAffine.Point) :
    P ∈ squareFixed C k ↔ frobeniusPoints C (frobeniusPoints C P) = P := Iff.rfl

private theorem squareFixed_xRep {P : (C⁄k).toAffine.Point} (h : P ∈ squareFixed C k) :
    (P.xRep 0) ^ (Fintype.card F ^ 2) = P.xRep 0 := by
  rw [mem_squareFixed_iff, frobeniusPoints_apply, frobeniusPoints_apply] at h
  rcases P with _ | ⟨x, y, hxy⟩
  · simp [← Point.zero_def]
  · rw [Point.map_some, Point.map_some, Point.some.injEq, FiniteField.coe_frobeniusAlgHom] at h
    rw [sq, pow_mul]
    exact h.1

instance finite_squareFixed : Finite (squareFixed C k) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hn : 1 < Fintype.card F ^ 2 := one_lt_pow₀ hq (by decide)
  have hf := finite_setOfPred_isRoot (X_pow_sub_X_ne_zero (R := k) hn)
  apply Set.Finite.to_subtype
  apply Set.Finite.of_finite_fibers (fun P : (C⁄k).toAffine.Point => P.xRep 0)
  · apply hf.subset
    rintro _ ⟨P, hp, rfl⟩
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact squareFixed_xRep C k hp
  · intro x _
    exact (finite_preimage_xRep0 (W := (C⁄k).toAffine) x).subset Set.inter_subset_right

#print axioms squareFixed
#print axioms mem_squareFixed_iff
#print axioms finite_squareFixed

end PrimeTwists.TateReduction
