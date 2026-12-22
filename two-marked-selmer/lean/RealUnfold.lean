import RealUnfoldLimit
import RealUnfoldNull
import RealUnfoldVolume
import JacobianRealPatch
import SectionAtlasReal
import ComparisonAdelicGrid

/-! # The archimedean factor for the diagonal lattice

The normalized real weights include the central factor eight. The eightfold
group covering cancels it, while the class-to-stabilizer ratio contributes
one half. Exceptional tensors and labels have measure zero independently. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace TwoMarked.RealUnfold
open Orbit QuarticGap Covolume RealCount Jacobian LocalLift Comparison.Tensor

def permute : X ≃ᵐ GridPoint := MeasurableEquiv.piCongrLeft (fun _ => ℝ) pos

theorem permutation : MeasurePreserving permute volume volume :=
  measurePreserving_piCongrLeft (fun _ => (volume : Measure ℝ)) pos

theorem permute_eq (x : X) : unflatten (permute x) = pack.symm x := by
  ext i j
  change permute x (i,j) = x (pos.symm (i,j))
  simpa only [permute,Equiv.apply_symm_apply] using
    MeasurableEquiv.piCongrLeft_apply_apply pos (β := fun _ => ℝ) x (pos.symm (i,j))

theorem unit_measurable : MeasurableSet unitTensors := by
  have hs : IsClosed {B : Tensor | Soluble B} := by
    simp_rw [← RealPlace.real_soluble_iff]
    exact RealPlace.real_soluble_closed
  have hd := isOpen_ne_fun continuous_firstQuartic.disc (continuous_const (y := (0:ℝ)))
  exact (closed_unitLabels.preimage readLabel_continuous).measurableSet.inter
    (hd.measurableSet.inter hs.measurableSet)

theorem unit_smooth : ∀ B ∈ unitTensors, Smooth B := by
  intro B hb i
  rw [disc_quarticOf_eq B i 0]
  exact hb.2.1

theorem grid_integral (n : ℕ) :
    (∫ x, gridWeight n x) = (boxIntegral unitTensors n).toReal := by
  rw [← permutation.integral_comp' (gridWeight n)]
  have hw : Measurable (fun v : X => 8 * w unitTensors n (pack.symm v)) :=
    measurable_const.mul ((measurable_w unit_measurable unit_smooth n).comp
      unpack_continuous.measurable)
  have he (v : X) : ENNReal.ofReal (gridWeight n (permute v)) =
      8 * w unitTensors n (pack.symm v) := by
    rw [gridWeight,permute_eq,ENNReal.ofReal_mul (by norm_num),w]
    norm_num
  have hm : Measurable (fun v : X => gridWeight n (permute v)) := by
    have hu : Measurable (fun v : X => ENNReal.ofReal (gridWeight n (permute v))) := by
      simp_rw [he]
      exact hw
    simpa only [ENNReal.toReal_ofReal (gridWeight_nonneg _ _)] using hu.ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => gridWeight_nonneg _ _))
    hm.aestronglyMeasurable]
  simp_rw [he]
  rfl

theorem mass_limit : Comparison.Tensor.RealMass := by
  obtain ⟨D,hD⟩ := SectionAtlas.real
  obtain ⟨ι,_,f,hsep,he,ha,hsub,hd,hc⟩ := real_sections hD
  have hlabels : ∀ᵐ a ∂volume.restrict unitLabels,
      ∑' i, (f i).contribution a = (2 : ℝ≥0∞)⁻¹ := by
    filter_upwards [ae_restrict_mem closed_unitLabels.measurableSet,
      ae_restrict_of_ae Exceptional.real_labels] with a ha hg
    exact hd a ha hg
  have htens : ∀ᵐ v : X, pack.symm v ∈ unitTensors →
      ∃! i, pack.symm v ∈ (f i).image := by
    filter_upwards [permutation.quasiMeasurePreserving.ae Exceptional.real_tensors] with v hv
    intro h
    apply hc _ h
    rw [← permute_eq]
    exact hv
  have h := box_limit_real f closed_unitLabels.measurableSet
    (by rw [label_volume];finiteness) unit_measurable unit_smooth hsep he ha hsub hlabels htens
  rw [Measure.real,label_volume,ENNReal.toReal_ofNat] at h
  exact h.congr fun n => (grid_integral n).symm

end TwoMarked.RealUnfold

#print axioms TwoMarked.RealUnfold.mass_limit
