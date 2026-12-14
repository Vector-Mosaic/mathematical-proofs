import PrimeTwists.ClassPoint

/-!
# Field of definition of a geometric point

Adjoining two algebraic coordinates gives a number field of definition.
The height identity in this argument permits a nonzero complex scalar.
Its truth depends only on whether the point has finite order, which is
preserved by every embedding into the chosen algebraic closure.
-/

namespace PrimeTwists.Canonical

open scoped Classical WeierstrassCurve
open WeierstrassCurve.Affine

/-- Every geometric point has a number-field realization. The point at
infinity already has a realization over the rational numbers. -/
theorem field_point (B : ShortCurve) (P : Tate.Points B.model) :
    ∃ (Y : GenusPoint B) (ι : Y.field →ₐ[ℚ] Tate.K), Tate.embedPoint B ι Y.point = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨⟨ℚ, 0⟩, Algebra.ofId ℚ Tate.K, map_zero _⟩
  let F := IntermediateField.adjoin ℚ ({x,y} : Set Tate.K)
  let : NumberField F := NumberField.of_module_finite ℚ F
  let a : F := ⟨x, IntermediateField.subset_adjoin ℚ {x,y} (by simp)⟩
  let b : F := ⟨y, IntermediateField.subset_adjoin ℚ {x,y} (by simp)⟩
  have hab := (baseChange_nonsingular B.model (f := F.val) F.val.injective a b).mp hxy
  exact ⟨⟨F, .some a b hab⟩, F.val, rfl⟩

/-- Since the normalization scalar may be chosen separately for each
identity, matching vanishing is necessary and sufficient. -/
theorem height_identity_iff {B : ShortCurve} (Y : GenusPoint B) (d : ℂ) :
    Y.HeightIdentity d ↔ (addOrderOf Y.point = 0 ↔ d ≠ 0) := by
  refine ⟨Y.criterion, fun h => ?_⟩
  have hh : addOrderOf Y.point = 0 ↔ (Y.point.canonicalHeight : ℂ) ≠ 0 :=
    height_criterion B Y.point _ 1 one_ne_zero (one_mul _).symm
  by_cases hy : (Y.point.canonicalHeight : ℂ) = 0
  · have hd : d = 0 := by
      by_contra hne
      exact (hh.mp (h.mpr hne)) hy
    exact ⟨1, one_ne_zero, by rw [hd, hy, mul_zero]⟩
  · exact ⟨_, div_ne_zero (h.mp (hh.mpr hy)) hy, (div_mul_cancel₀ d hy).symm⟩

/-- Independence of the height identity from the chosen realization.
This does not assert equality of numerical height normalizations. -/
theorem compare_height {B : ShortCurve} (Y Z : GenusPoint B)
    (ι : Y.field →ₐ[ℚ] Tate.K) (κ : Z.field →ₐ[ℚ] Tate.K)
    (h : Tate.embedPoint B ι Y.point = Tate.embedPoint B κ Z.point) (d : ℂ) :
    Y.HeightIdentity d ↔ Z.HeightIdentity d := by
  rw [height_identity_iff, height_identity_iff, ← Tate.embedPoint_order B ι Y.point,
    h, Tate.embedPoint_order B κ Z.point]

#print axioms field_point
#print axioms height_identity_iff
#print axioms compare_height

end PrimeTwists.Canonical
