import RealUnfoldArea

/-! # Tensor mass by countable change of variables

Normalization uses the eight lifts of each effective integral transformation.
The real branch index and the real stabilizer order enter independently. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace TwoMarked.RealUnfold
open Orbit Covolume RealCount Jacobian

def boxIntegral (U : Set Tensor) (n : ℕ) :=
  ∫⁻ v : X, 8 * w U n (pack.symm v)

variable {U : Set Tensor} {ι : Type} [Countable ι] (f : ι → Branch U)

omit [Countable ι] in
theorem cover_sum (hsep : ∀ i, (f i).Separate) (he : ∀ i, (f i).Stabilizers)
    (hc : ∀ᵐ v : X, pack.symm v ∈ U → ∃! i, pack.symm v ∈ (f i).image) (n : ℕ) :
    ∀ᵐ v : X, (∑' i, (f i).share n v) = 8 * w U n (pack.symm v) := by
  filter_upwards [hc] with v hv
  have h i := (f i).share_value (hsep i) (he i) n v
  by_cases hU : pack.symm v ∈ U
  · obtain ⟨j,hj,hu⟩ := hv hU
    rw [tsum_eq_single j, h, ite_eq_left hj]
    intro i hi
    rw [h, ite_eq_right (mt (hu i) hi)]
  · have h0 (i : ι) : (f i).share n v = 0 := by
      rw [h, ite_eq_right (fun h => hU ((f i).subset h))]
    simp_rw [h0,tsum_zero,w,weight_vanish _ (show pack.symm v ∉ cutoff U n from
      fun h => hU h.1),ENNReal.ofReal_zero,mul_zero]

theorem box_eq (hm : MeasurableSet U) (hs : ∀ B ∈ U, Smooth B)
    (hsep : ∀ i, (f i).Separate) (he : ∀ i, (f i).Stabilizers)
    (ha : ∀ i, (f i).Analytic)
    (hc : ∀ᵐ v : X, pack.symm v ∈ U → ∃! i, pack.symm v ∈ (f i).image) (n : ℕ) :
    boxIntegral U n = jac * branches f n := by
  unfold boxIntegral branches
  rw [← lintegral_congr_ae (cover_sum f hsep he hc n),
    lintegral_tsum (fun i => ((f i).measurable_share (ha i) hm hs n).aemeasurable),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun i => (f i).share_integral (ha i) hm hs n

theorem box_limit {L : Set Labels} (hL : MeasurableSet L)
    (hm : MeasurableSet U) (hs : ∀ B ∈ U, Smooth B)
    (hsep : ∀ i, (f i).Separate) (he : ∀ i, (f i).Stabilizers)
    (ha : ∀ i, (f i).Analytic) (hsub : ∀ i, (f i).A ⊆ L)
    (hd : ∀ᵐ a ∂volume.restrict L, ∑' i, (f i).contribution a = (2 : ℝ≥0∞)⁻¹)
    (hc : ∀ᵐ v : X, pack.symm v ∈ U → ∃! i, pack.symm v ∈ (f i).image) :
    Tendsto (boxIntegral U) atTop
      (𝓝 (jac * (ENNReal.ofReal groupReal * ((2 : ℝ≥0∞)⁻¹ * volume L)))) := by
  have h := total_branches f hL hm hs hsub hd
  exact (ENNReal.Tendsto.const_mul (a := jac) h (Or.inr (by unfold jac; finiteness))).congr
    (fun n => (box_eq f hm hs hsep he ha hc n).symm)

theorem box_limit_real {L : Set Labels} (hL : MeasurableSet L) (hf : volume L ≠ ∞)
    (hm : MeasurableSet U) (hs : ∀ B ∈ U, Smooth B)
    (hsep : ∀ i, (f i).Separate) (he : ∀ i, (f i).Stabilizers)
    (ha : ∀ i, (f i).Analytic) (hsub : ∀ i, (f i).A ⊆ L)
    (hd : ∀ᵐ a ∂volume.restrict L, ∑' i, (f i).contribution a = (2 : ℝ≥0∞)⁻¹)
    (hc : ∀ᵐ v : X, pack.symm v ∈ U → ∃! i, pack.symm v ∈ (f i).image) :
    Tendsto (fun n => (boxIntegral U n).toReal) atTop
      (𝓝 (volume.real L * factorReal)) := by
  have h := box_limit f hL hm hs hsep he ha hsub hd hc
  have ht : jac * (ENNReal.ofReal groupReal * ((2 : ℝ≥0∞)⁻¹ * volume L)) ≠ ∞ := by
    unfold jac
    finiteness
  have hpos : 0 ≤ groupReal := by rw [groupReal_eq];positivity
  convert (ENNReal.tendsto_toReal ht).comp h using 2
  · rfl
  rw [RealUnfold.jac, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal hpos, Real.norm_eq_abs,
    ENNReal.toReal_ofNat, Measure.real, factorReal]
  ring

end TwoMarked.RealUnfold
