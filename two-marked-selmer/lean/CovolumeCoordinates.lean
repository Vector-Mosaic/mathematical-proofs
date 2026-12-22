import CovolumeLebesgue
import CovolumeFour

/-!
# Product charts and their push-forward to the real group
-/
noncomputable section
open Matrix Set MeasureTheory
open scoped MatrixGroups
namespace TwoMarked.Covolume

theorem slChart_measurable : Measurable slChart := by
  have he : MeasurableEmbedding (fun g : SL(2,ℝ) => g.val) :=
    Topology.IsClosedEmbedding.measurableEmbedding (α := SL(2,ℝ)) SpecialLinearGroup.isClosedEmbedding_val
  apply he.measurable_comp_iff.mp
  have hv : (fun g : SL(2,ℝ) => g.val) ∘ slChart =
      fun z => if 1+z 0 ≠ 0 then Jacobian.chart z else 1 := by
    funext z
    change (slChart z).val = if 1+z 0 ≠ 0 then Jacobian.chart z else 1
    by_cases h : 1 + z 0 ≠ 0
    · rw [ite_eq_left h, chart_val h]
    · erw [ite_eq_right h, slChart, dite_eq_right h]
      rfl
  rw [hv]
  apply Measurable.ite _ _ measurable_const
  · exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  · apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    fin_cases i <;> fin_cases j <;> simp [Jacobian.chart] <;> fun_prop

theorem sl_chart_preserves {s : Set Triple} (hs : MeasurableSet s)
    (ha : ∀ z ∈ s, 0 < 1+z 0) :
    MeasurePreserving slChart (volume.restrict s) (slHaar.restrict (slChart '' s)) := by
  refine ⟨slChart_measurable,?_⟩
  ext t ht
  rw [Measure.map_apply slChart_measurable ht,
    Measure.restrict_apply (slChart_measurable ht), Measure.restrict_apply ht,
    inter_comm, inter_comm t, ← image_inter_preimage]
  exact (sl_chart_measure (hs.inter (slChart_measurable ht)) (fun z hz => ha _ hz.1)).symm

def slCoords (g : SL(2,ℝ)) (z : Triple) := g * slChart z

theorem slCoords_preserves (g : SL(2,ℝ)) {s : Set Triple} (hs : MeasurableSet s)
    (ha : ∀ z ∈ s, 0 < 1+z 0) :
    MeasurePreserving (slCoords g) (volume.restrict s) (slHaar.restrict (slCoords g '' s)) := by
  have h := ((left_preserves g).restrict_image_emb
    (MeasurableEquiv.mulLeft g).measurableEmbedding _).comp (sl_chart_preserves hs ha)
  rw [image_image] at h
  exact h

abbrev Parameters := Fin 4 → Triple
def fourCoords (g : Four ℝ) : Parameters → Four ℝ := Pi.map (fun i => slCoords (g i))

theorem four_coords_preserves (g : Four ℝ) {s : Set Triple} (hs : MeasurableSet s)
    (ha : ∀ z ∈ s, 0 < 1+z 0) :
    let B : Set Parameters := univ.pi (fun _ => s)
    MeasurePreserving (fourCoords g) (volume.restrict B)
      (fourHaar.restrict (fourCoords g '' B)) := by
  dsimp only [fourCoords,fourHaar]
  rw [volume_pi, piMap_image_univ_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun i => slCoords_preserves (g i) hs ha)

end TwoMarked.Covolume
