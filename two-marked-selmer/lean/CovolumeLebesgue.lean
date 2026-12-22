import CovolumeDerivative
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Flat local coordinates for the real group measure

The hyperbolic factor cancels the transition determinant exactly.
In particular Haar measure normalized by the arithmetic covolume agrees
with ordinary Lebesgue measure in the polynomial orbit calculation.
-/
noncomputable section
open Matrix Set MeasureTheory
open scoped MatrixGroups
namespace TwoMarked.Covolume

theorem chart_region {s : Set Triple} (ha : ∀ z ∈ s, 0 < 1+z 0) :
    slChart '' s =
      (fun g => rotate * g) ⁻¹' (frame.symm ⁻¹' (embed ⁻¹' (transition '' s))) := by
  ext g
  simp only [mem_preimage,mem_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(transition_eq (ha _ hz)).symm⟩
  · rintro ⟨z,hz,h⟩
    rw [← transition_eq (ha _ hz)] at h
    exact ⟨z,hz,mul_left_cancel (frame.symm.injective (embed_injective h))⟩

theorem measure_transition {s : Set Triple} (hs : MeasurableSet s)
    (ha : ∀ z ∈ s, 0 < 1+z 0) : MeasurableSet (transition '' s) :=
  hs.image_of_continuousOn_injOn
    (fun z hz => (derivative_spec (ha z hz)).continuousAt.continuousWithinAt)
    (transition_injective.mono (fun z hz => ha z hz))

theorem measurable_chart_image {s : Set Triple} (hs : MeasurableSet s)
    (ha : ∀ z ∈ s, 0 < 1+z 0) : MeasurableSet (slChart '' s) := by
  rw [chart_region ha]
  exact (left_preserves rotate).measurable
    (frame_inverse_preserves.measurable (embed_preserves.measurable (measure_transition hs ha)))

theorem sl_chart_measure {s : Set Triple} (hs : MeasurableSet s)
    (ha : ∀ z ∈ s, 0 < 1+z 0) :
    slHaar (slChart '' s) = volume s := by
  have ht := measure_transition hs ha
  have he := embed_preserves.measurable ht
  have hm : transition '' s ⊆ block ⁻¹' stripRegion := by
    rintro _ ⟨z,hz,rfl⟩
    exact transition_map (ha _ hz)
  have hf := fun z (hz : z ∈ s) => (derivative_spec (ha z hz)).hasFDerivWithinAt (s := s)
  rw [chart_region ha, (left_preserves rotate).measure_preimage
        (frame_inverse_preserves.measurable he).nullMeasurableSet,
      frame_inverse_preserves.measure_preimage he.nullMeasurableSet,
      baseSpin_integral ht hm,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf
        (transition_injective.mono (fun z hz => ha z hz)) weight,
      ← setLIntegral_one (μ := volume) s]
  apply setLIntegral_congr_fun hs
  intro z hz
  have hy : 0 < transition z 1 := yHeight_pos (ha z hz) _
  dsimp only
  rw [determinant z (ha z hz), abs_of_pos (by positivity), weight,
    ← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity),
    ENNReal.ofReal_one]

end TwoMarked.Covolume
