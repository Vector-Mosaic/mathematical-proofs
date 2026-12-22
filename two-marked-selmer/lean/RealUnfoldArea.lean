import RealUnfoldCells

/-! # Area of a real branch, without any fundamental-domain boundary assumption -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace TwoMarked.RealUnfold
open Orbit Covolume RealCount Jacobian

def jac : ℝ≥0∞ := ENNReal.ofReal ‖(48:ℝ) * 4^8‖

theorem unpack_continuous : Continuous (pack.symm : X → Tensor) :=
  continuous_matrix fun _ _ => continuous_apply _

theorem sum_cells {A : Set Labels} (ha : MeasurableSet A)
    (F : Labels × Packet → ℝ≥0∞) :
    (∑' k, ∫⁻ q, F q ∂(volume.restrict A).prod (packetHaar.restrict (realCell k))) =
      ∫⁻ q, F q ∂(volume.restrict A).prod packetHaar := by
  have hd : Pairwise (Function.onFun Disjoint (fun k => A ×ˢ realCell k)) := by
    intro i j h
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (real_disjoint h) hx.2 hy.2
  have h := lintegral_iUnion (μ := (volume.prod packetHaar))
    (fun k => ha.prod (realCell_measurable k)) hd F
  rw [← prod_iUnion,real_cover,← Measure.prod_restrict,Measure.restrict_univ] at h
  simp_rw [Measure.prod_restrict]
  exact h.symm

local instance : SecondCountableTopology (Mat ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin 4 → Fin 4 → ℝ))
local instance : OpensMeasurableSpace (Mat ℝ) :=
  inferInstanceAs (OpensMeasurableSpace (Fin 4 → Fin 4 → ℝ))

namespace Branch
variable {U : Set Tensor} (b : Branch U)

lemma ae_eval (ν : Measure Packet) :
    AEMeasurable b.eval ((volume.restrict b.A).prod ν) := by
  have h1 : Measurable (Function.uncurry packetAction) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun x => continuous_action (packetPoint x)) measurable_packetAction
  have h2 : AEMeasurable b.σ (volume.restrict b.A) := b.cont.aemeasurable b.meas
  have h3 := h2.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst (ν := ν))
  have h4 : AEMeasurable (fun q : Labels × Packet => (b.σ q.1,q.2))
      ((volume.restrict b.A).prod ν) := h3.prodMk measurable_snd.aemeasurable
  have he : b.eval = Function.uncurry packetAction ∘
      (fun q : Labels × Packet => (b.σ q.1,q.2)) := by funext q; rfl
  rw [he]
  exact h1.comp_aemeasurable h4

theorem chart_sum (hm : MeasurableSet U) (hs : ∀ B ∈ U, Smooth B) (n : ℕ) :
    (∑' k, ∫⁻ v in b.domain k, w U n (pack.symm (b.chart k v))) = b.amount n := by
  let F := w U n ∘ b.eval
  have hF (ν : Measure Packet) : AEMeasurable F ((volume.restrict b.A).prod ν) :=
    (measurable_w hm hs n).comp_aemeasurable (b.ae_eval _)
  have h : b.amount n = ∫⁻ q, F q ∂(volume.restrict b.A).prod packetHaar :=
    lintegral_lintegral (hF _)
  rw [h, ← sum_cells b.meas]
  apply tsum_congr
  intro k
  rw [← (point_measure k b.meas).lintegral_comp' (hF _)]
  apply setLIntegral_congr_fun (inputs_measurable k b.meas)
  intro v hv
  dsimp only
  rw [b.chart_point hv, LinearEquiv.symm_apply_apply]
  rfl

def share (n : ℕ) (v : X) : ℝ≥0∞ :=
  (b.e : ℝ≥0∞)⁻¹ * (w U n (pack.symm v) * ((b.fibre (pack.symm v)).encard : ℝ≥0∞))

theorem share_value (hs : b.Separate) (he : b.Stabilizers) (n : ℕ) (v : X) :
    b.share n v = if pack.symm v ∈ b.image then 8 * w U n (pack.symm v) else 0 := by
  rw [share,b.fibre_count hs he,indicator_apply]
  split
  · have hp := b.pos
    calc
      _ = ((b.e : ℝ≥0∞)⁻¹ * ↑b.e) * (8 * w U n (pack.symm v)) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel (by exact_mod_cast hp.ne') (by finiteness),one_mul]
  · rw [mul_zero,mul_zero]

theorem measurable_share (hb : b.Analytic) (hm : MeasurableSet U)
    (hs : ∀ B ∈ U, Smooth B) (n : ℕ) : Measurable (b.share n) := by
  refine measurable_const.mul (((measurable_w hm hs n).comp unpack_continuous.measurable).mul ?_)
  simp_rw [← b.fibre_eq, ← Area.count_sum]
  exact Measurable.tsum fun k =>
    (b.scales hb k).measurable_count (inputs_measurable k b.meas)

theorem share_integral (hb : b.Analytic) (hm : MeasurableSet U)
    (hs : ∀ B ∈ U, Smooth B) (n : ℕ) :
    (∫⁻ v, b.share n v) = jac * ((b.e : ℝ≥0∞)⁻¹ * b.amount n) := by
  have h :=
    Area.weighted_family (b.scales hb) (fun k => inputs_measurable k b.meas)
      ((measurable_w hm hs n).comp unpack_continuous.measurable)
  simp only [Function.comp_apply, b.fibre_eq] at h
  rw [b.chart_sum hm hs] at h
  unfold share
  have hp := b.pos
  rw [lintegral_const_mul' _ _ (by finiteness),h,mul_left_comm]
  rfl

end Branch
end TwoMarked.RealUnfold
