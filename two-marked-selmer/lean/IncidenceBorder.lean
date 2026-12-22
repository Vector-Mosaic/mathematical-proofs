import IncidenceBorderChange
import IncidenceBorderIntegral
import IncidenceRational

/-! # A nonzero bordered determinant forces a small integral flag

The five weights are the four squared lengths and one. If the integral
bordered determinant is nonzero, its absolute value is at least one.
Making the four completions perpendicular therefore bounds the product
of the four primitive lengths by a fifth power of the box radius. -/

noncomputable section
namespace TwoMarked.Incidence

open Transference Flags Geometric

theorem border_height (B : Vec 16) {r : ℝ} (hr : 0 ≤ r) (hb : B ∈ cube 16 ⌊r⌋₊)
    (v w : Inputs) (hw : ∀ i, Flags.wedge (v i) (w i) = 1)
    (hs : Singular B (fun i j => (v i j : ℚ)))
    (hL : Geometric.L B (fun i j => (v i j : ℚ)) (fun i j => (w i j : ℚ)) ≠ 0) :
    flagHeight v ≤ 120*(32*r)^5 := by
  have hv := Border.nonzero hw
  apply Border.det_bound hv _ (Border.tensor_bound hr hb hv) _ (Border.integer_nonzero hL)
  change Geometric.L B (Border.real v) (Border.perp v) = _
  rw [Border.perp_shift hw, (Border.singular_real hs).L_shift, Border.real_det]

/-- Descend a unique geometric flag and keep the resulting primitive
representative short in the original integral coordinates. -/
theorem small_primitive {K : Type} [Field K] [CharZero K] [IsGalois ℚ K]
    (B : Tensor) {r : ℝ} (hr : 0 ≤ r) (hb : B ∈ cube 16 ⌊r⌋₊)
    {x : Frame K} (hs : Singular B x) (hu : Geometric.Unique B x)
    (hL : ∀ v w : Frame K, Singular B v → Adapted v w → Geometric.L B v w ≠ 0) :
    ∃ v : Inputs, (∀ i, v i ≠ 0) ∧ flagHeight v ≤ 120*(32*r)^5 ∧
      Geometric.Unique B (fun i j => (v i j : K)) := by
  obtain ⟨v,w,hw,hv,hvQ,hLQ,huK⟩ := primitive_basis B hs hu hL
  exact ⟨v,hv,border_height B hr hb v w hw hvQ hLQ,huK⟩

end TwoMarked.Incidence

#print axioms TwoMarked.Incidence.border_height
#print axioms TwoMarked.Incidence.small_primitive
