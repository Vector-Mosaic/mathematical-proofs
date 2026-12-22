import JacobianNormalized
import JacobianLinearHaar
import ComparisonAdelicHaar

/-! # Comparison of integral and field coordinates on p-adic boxes -/
open MeasureTheory Metric Set
open scoped ENNReal TwoMarked.Comparison.PadicBox
noncomputable section
namespace TwoMarked.Jacobian.PadicVolume
open TwoMarked.Comparison
variable (p : ℕ) [Fact p.Prime]

theorem coe_measurable : MeasurableEmbedding (fun x : ℤ_[p] => (x : ℚ_[p])) := by
  have hc : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
  exact (hc.isClosedEmbedding (fun _ _ e => Subtype.ext e)).measurableEmbedding

theorem coe_range : range (fun x : ℤ_[p] => (x : ℚ_[p])) = closedBall 0 1 := by
  ext x
  rw [Metric.mem_closedBall,dist_zero_right]
  exact ⟨fun ⟨z,hz⟩ => hz ▸ z.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem coe_comap : (scalar p).comap (fun x : ℤ_[p] => (x : ℚ_[p])) = PadicBox.scalar p := by
  let i := fun x : ℤ_[p] => (x : ℚ_[p])
  let ν := (scalar p).comap i
  have hu : ν univ = 1 := by
    rw [show ν = _ from rfl,(coe_measurable p).comap_apply,image_univ,coe_range,scalar_one]
  have : IsProbabilityMeasure ν := ⟨hu⟩
  have : ν.IsAddLeftInvariant := by
    constructor
    intro a
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs]
    unfold ν
    rw [(coe_measurable p).comap_apply,(coe_measurable p).comap_apply]
    have h : i '' ((a + ·) ⁻¹' s) = (i a + ·) ⁻¹' (i '' s) := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨a+z,hz,PadicInt.coe_add a z⟩
      · rintro ⟨z,hz,hy⟩
        refine ⟨z-a,?_,?_⟩
        · simpa only [mem_preimage,add_sub_cancel] using hz
        · change (↑(z-a) : ℚ_[p]) = y
          change (z : ℚ_[p]) = ↑a + y at hy
          rw [PadicInt.coe_sub,hy,add_sub_cancel_left]
    exact (congrArg (scalar p) h).trans (measure_preimage_add _ _ _)
  change ν = _
  rw [Measure.addHaarMeasure_unique ν (PadicBox.unit p)]
  change ν univ • _ = _
  rw [hu,one_smul]
  rfl

theorem coe_map : (PadicBox.scalar p).map (fun x : ℤ_[p] => (x : ℚ_[p])) =
    (scalar p).restrict (closedBall 0 1) := by
  rw [← coe_comap, (coe_measurable p).map_comap,coe_range]

variable (I : Type) [Fintype I]
def inclusion (x : I → ℤ_[p]) (i : I) := (x i : ℚ_[p])

theorem box_pi {r : ℝ} (hr : 0 ≤ r) :
    closedBall (0 : I → ℚ_[p]) r =
      Set.pi univ (fun _ : I => closedBall (0 : ℚ_[p]) r) := by
  ext x
  simp [pi_norm_le_iff_of_nonneg hr]

theorem inclusion_map : (PadicBox.μ p I).map (inclusion p I) =
    (box (scalar p) I).restrict (closedBall 0 1) := by
  unfold inclusion PadicBox.μ box
  rw [Measure.pi_map_pi (f := fun _ : I => fun x : ℤ_[p] => (x : ℚ_[p]))
    (fun _ => (coe_measurable p).measurable.aemeasurable),box_pi p I zero_le_one,
    Measure.restrict_pi_pi]
  simp_rw [coe_map p]

theorem inclusion_embedding : MeasurableEmbedding (inclusion p I) := by
  have hc : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
  have ht : Continuous (inclusion p I) := continuous_pi fun i => hc.comp (continuous_apply i)
  exact (ht.isClosedEmbedding (fun _ _ e => funext fun i => Subtype.ext (congrFun e i))).measurableEmbedding

theorem inclusion_image (s : Set (I → ℤ_[p])) :
    box (scalar p) I (inclusion p I '' s) = PadicBox.μ p I s := by
  have h : inclusion p I '' s ⊆ closedBall 0 1 := by
    rw [box_pi p I zero_le_one]
    rintro _ ⟨x,_,rfl⟩ i _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (x i).property
  rw [← Set.inter_eq_left.mpr h,← Measure.restrict_apply' measurableSet_closedBall,← inclusion_map,
    (inclusion_embedding p I).map_apply, preimage_image_eq _ (inclusion_embedding p I).injective]

variable {I} {J : Type} [Fintype J]

theorem permuted_map (e : I ≃ J) :
    (PadicBox.μ p J).map (fun x => inclusion p I (x ∘ e)) =
      (box (scalar p) I).restrict (closedBall 0 1) := by
  have hp := measurePreserving_piCongrLeft (fun _ : I => PadicBox.scalar p) e.symm
  have he : (⇑(MeasurableEquiv.piCongrLeft (fun _ : I => ℤ_[p]) e.symm)) =
      (fun x : J → ℤ_[p] => x ∘ e) := by
    funext x i
    simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℤ_[p]) e.symm x (e i)
  rw [he] at hp
  rw [← inclusion_map,← show (PadicBox.μ p J).map (fun x : J → ℤ_[p] => x ∘ e) =
    PadicBox.μ p I from hp.map_eq,Measure.map_map (inclusion_embedding p I).measurable hp.measurable]
  rfl

end TwoMarked.Jacobian.PadicVolume
