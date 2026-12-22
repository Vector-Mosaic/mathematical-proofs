import RealCountRegion

/-! # The unit label window has volume twelve

The `r,s` window is a hexagon. Its vertical sections have length
`2 − |r|` on `[-1,1]`, and the first two coordinates are unrestricted there. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace TwoMarked.RealUnfold
open RealCount

def segment : Set ℝ := Icc (-1) 1

def hex : Set (ℝ × ℝ) := {p | p.1 ∈ segment ∧ p.2 ∈ segment ∧ p.1+p.2 ∈ segment}

theorem hex_measurable : MeasurableSet hex :=
  (measurable_fst measurableSet_Icc).inter
    ((measurable_snd measurableSet_Icc).inter ((measurable_fst.add measurable_snd) measurableSet_Icc))

theorem hex_section (x : ℝ) :
    volume (Prod.mk x ⁻¹' hex) = segment.indicator (fun y => ENNReal.ofReal (2 - |y|)) x := by
  by_cases hx : x ∈ segment
  · rw [indicator_of_mem hx]
    by_cases h : 0 ≤ x
    · have he : Prod.mk x ⁻¹' hex = Icc (-1) (1-x) := by
        ext y
        simp only [hex,mem_preimage,mem_ofPred_eq,segment,mem_Icc]
        obtain ⟨h1,h2⟩ := hx
        constructor <;> rintro hh <;> constructor <;> grind
      rw [he,Real.volume_Icc,abs_of_nonneg h]
      congr 1
      ring
    · have he : Prod.mk x ⁻¹' hex = Icc (-1-x) 1 := by
        ext y
        simp only [hex,mem_preimage,mem_ofPred_eq,segment,mem_Icc]
        obtain ⟨h1,h2⟩ := hx
        constructor <;> rintro hh <;> constructor <;> grind
      rw [he,Real.volume_Icc,abs_of_nonpos (le_of_not_ge h)]
      congr 1
      ring
  · have he : Prod.mk x ⁻¹' hex = ∅ := eq_empty_of_forall_notMem (fun _ hy => hx hy.1)
    rw [he,measure_empty,indicator_of_notMem hx]

theorem absolute_area : (∫ x : ℝ in (-1)..1, |x|) = 1 := by
  have hl : (∫ x : ℝ in (-1)..0, |x|) = ∫ x : ℝ in (-1)..0, -x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    exact fun _ h => abs_of_nonpos h.2
  have hr : (∫ x : ℝ in 0..1, |x|) = ∫ x : ℝ in 0..1, x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num)]
    exact fun _ h => abs_of_nonneg h.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((show Continuous (fun x : ℝ => |x|) from continuous_id.abs).intervalIntegrable (-1 : ℝ) 0)
    ((show Continuous (fun x : ℝ => |x|) from continuous_id.abs).intervalIntegrable 0 1), hl, hr,
    intervalIntegral.integral_neg,integral_id,integral_id]
  norm_num

theorem hex_volume : volume hex = 3 := by
  have hnn : 0 ≤ᵐ[volume.restrict segment] (fun x : ℝ => 2 - |x|) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet segment from measurableSet_Icc)] with x hx
    exact sub_nonneg.mpr ((abs_le.mpr hx).trans (by norm_num))
  have hi : Integrable (fun x : ℝ => 2 - |x|) (volume.restrict segment) :=
    (continuous_const.sub continuous_id.abs).integrableOn_Icc
  rw [Measure.volume_eq_prod,Measure.prod_apply hex_measurable]
  simp_rw [hex_section]
  rw [lintegral_indicator (show MeasurableSet segment from measurableSet_Icc),
    ← ofReal_integral_eq_lintegral_ofReal hi hnn,segment,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => |x|) from continuous_id.abs).intervalIntegrable _ _),
    absolute_area,intervalIntegral.integral_const]
  norm_num

theorem label_preserving :
    MeasurePreserving (fun x : Fin 4 → ℝ => (x 0,x 1,x 2,x 3)) volume volume := by
  have h2 : MeasurePreserving (fun x : Fin 2 → ℝ => (x 0,x 1)) volume volume :=
    volume_preserving_piFinTwo (fun _ => ℝ)
  have h3 : MeasurePreserving (fun x : Fin 3 → ℝ => (x 0,x 1,x 2)) volume volume :=
    ((MeasurePreserving.id volume).prod h2).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  exact ((MeasurePreserving.id volume).prod h3).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)

theorem label_volume : volume unitLabels = 12 := by
  have hm : MeasurableSet segment := measurableSet_Icc
  have he : unitLabels =
      (fun x : Fin 4 → ℝ => (x 0,x 1,x 2,x 3)) ⁻¹' (segment ×ˢ segment ×ˢ hex) := by
    ext a
    simp only [unitLabels,mem_ofPred_eq,mem_preimage,mem_prod,hex,segment,mem_Icc,abs_le]
  rw [he,label_preserving.measure_preimage (hm.prod (hm.prod hex_measurable)).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod ℝ (ℝ × ℝ),
    Measure.prod_prod,hex_volume,segment,Real.volume_Icc]
  norm_num

end TwoMarked.RealUnfold
