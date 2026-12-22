import JacobianArea

/-! # Area formula with arbitrary nonnegative measurable weights -/
open MeasureTheory Set Topology
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian.Area
variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
  [TopologicalSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
  [TopologicalSpace F] [BorelSpace F]
  {μ : Measure E} {ν : Measure F} {f : E → F} {A : Set E} {J : ℝ≥0∞}

omit [SecondCountableTopology E] in
theorem weighted_patch (hc : ContinuousOn f A) (hm : MeasurableSet A) (hi : InjOn f A)
    (h : ∀ ⦃r⦄, r ⊆ A → MeasurableSet r →
      MeasurableSet (f '' r) ∧ ν (f '' r) = J * μ r)
    {w : F → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y, w y * count f A y ∂ν) = J * ∫⁻ x in A, w (f x) ∂μ := by
  have hf := hc.aemeasurable (μ := μ) hm
  have he : ν.restrict (f '' A) = J • (μ.restrict A).map f := by
    ext t ht
    have ha : MeasurableSet (f ⁻¹' t ∩ A) := by
      have hh := MeasurableSet.subtype_image hm (hc.domRestrict.measurable ht)
      convert hh using 1
      ext x
      simp [and_comm]
    rw [Measure.restrict_apply ht,_root_.smul_apply,smul_eq_mul,
      Measure.map_apply_of_aemeasurable hf ht,Measure.restrict_apply' hm,← image_preimage_inter]
    exact (h inter_subset_right ha).2
  have eq : (fun y => w y * count f A y) = (f '' A).indicator w := by
    rw [injective_count hi]
    ext y
    by_cases hy : y ∈ f '' A <;> simp [hy]
  rw [eq,lintegral_indicator (h (subset_refl _) hm).1,he,
    lintegral_smul_measure,smul_eq_mul,lintegral_map' hw.aemeasurable hf]

theorem Scales.weighted (h : Scales μ ν f A J) (hm : MeasurableSet A)
    {w : F → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y, w y * count f A y ∂ν) = J * ∫⁻ x in A, w (f x) ∂μ := by
  obtain ⟨s,hu,hd,hs⟩ := h.partition hm
  have he : (fun y => w y * count f A y) = fun y => ∑' i, w y * count f (s i) y := by
    funext y
    rw [← hu,count_union f hd,ENNReal.tsum_mul_left]
  rw [he,lintegral_tsum,← hu,lintegral_iUnion (fun i => (hs i).1) hd,← ENNReal.tsum_mul_left]
  · refine tsum_congr fun i => ?_
    have sub : s i ⊆ A := hu ▸ subset_iUnion s i
    exact weighted_patch (h.1.mono sub) (hs i).1 (hs i).2.1 (hs i).2.2 hw
  · intro i
    have hmi := ((hs i).2.2 (subset_refl _) (hs i).1).1
    rw [injective_count (hs i).2.1]
    exact (hw.mul (measurable_one.indicator hmi)).aemeasurable

theorem Scales.integral (h : Scales μ ν f A J) (hm : MeasurableSet A) :
    (∫⁻ y, count f A y ∂ν) = J * μ A := by
  simpa using h.weighted hm (measurable_one : Measurable (1 : F → ℝ≥0∞))

end TwoMarked.Jacobian.Area
