import JacobianCoordinates

/-! # Passing from local field coordinates to the integral tensor and label cells -/

open MeasureTheory Set Metric
open scoped ENNReal TwoMarked.Comparison.PadicBox
noncomputable section
namespace TwoMarked.Jacobian.PadicVolume
open TwoMarked.Comparison
variable (p : ℕ) [Fact p.Prime] {I J : Type} [Fintype I] [Fintype J]

theorem mem_unit_iff (x : I → ℚ_[p]) :
    x ∈ closedBall 0 1 ↔ ∀ i, ‖x i‖ ≤ 1 := by
  simp [pi_norm_le_iff_of_nonneg zero_le_one]

theorem subset_unit {s : Set (I → ℚ_[p])} (h : ∀ x ∈ s, ∀ i, ‖x i‖ ≤ 1) :
    s ⊆ closedBall 0 1 := fun x hx => (mem_unit_iff p x).mpr (h x hx)

omit [Fintype J] in
theorem permuted_measurable (e : I ≃ J) :
    Measurable (fun x : J → ℤ_[p] => inclusion p I (x ∘ e)) :=
  (inclusion_embedding p I).measurable.comp (Measurable.of_eval fun i => measurable_pi_apply (e i))

theorem transfer_measure (e : I ≃ J) {s : Set (I → ℚ_[p])}
    (hs : MeasurableSet s) (hu : s ⊆ closedBall 0 1) :
    coordMeasure (scalar p) I s = PadicBox.μ p J ((fun x => inclusion p I (x ∘ e)) ⁻¹' s) := by
  rw [← Measure.map_apply (permuted_measurable p e) hs,permuted_map,
    Measure.restrict_apply hs,Set.inter_eq_left.mpr hu]

theorem transfer (e : I ≃ J) {s : Set (I → ℚ_[p])}
    (hs : MeasurableSet s) (hu : s ⊆ closedBall 0 1) :
    (coordMeasure (scalar p) I).real s =
      (PadicBox.μ p J).real ((fun x => inclusion p I (x ∘ e)) ⁻¹' s) :=
  congrArg ENNReal.toReal (transfer_measure p e hs hu)

end TwoMarked.Jacobian.PadicVolume
