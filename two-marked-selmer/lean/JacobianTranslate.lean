import JacobianValue
import JacobianScale

/-! # Left translated charts and their area formula -/
open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]

def packedAct (g : Fin 4 → Orbit.Small K) : V K →L[K] V K :=
  (pack.toLinearMap.comp ((action g).comp pack.symm.toLinearMap)).toContinuousLinearMap

theorem packedAct_apply (g : Fin 4 → Orbit.Small K) (x : V K) :
    packedAct g x = pack (transform g (pack.symm x)) := rfl

theorem packedAct_det (g : Fin 4 → Orbit.Small K) :
    LinearMap.det (packedAct g).toLinearMap = factor g ^ 8 := by
  have h : (packedAct g).toLinearMap = (Matrix.reindex pos.symm pos.symm (rho g)).toLin' := by
    apply LinearMap.ext
    intro x
    funext i
    change transform g (pack.symm x) (pos i).1 (pos i).2 =
      ((Matrix.reindex pos.symm pos.symm (rho g)).mulVec x) i
    rw [← rho_entry,← Equiv.sum_comp pos]
    simp [Matrix.mulVec,dotProduct]
  rw [h,LinearMap.det_toLin',Matrix.det_reindex_self,det_rho]

def translated (g : Fin 4 → Orbit.Small K) (σ : Y K → V K) (x : V K) : V K :=
  packedAct g (parameter σ x)

theorem translated_strict (g : Fin 4 → Orbit.Small K) {σ : Y K → V K} {x : V K}
    (hv : Valid x) (ha : AnalyticAt K σ (y x)) :
    HasStrictFDerivAt (translated g σ) (fderiv K (translated g σ) x) x :=
  ((packedAct g).analyticAt _).comp (analytic_parameter σ hv ha) |>.hasStrictFDerivAt

theorem translated_det {g : Fin 4 → Orbit.Small K} (hg : factor g = 1)
    {m : K} {σ : Y K → V K} {x : V K} (hv : Valid x)
    (ha : AnalyticAt K σ (y x)) (hr : Regular (pack.symm (σ (y x))))
    (he : ∀ᶠ a in 𝓝 (y x), invariant (σ a) = scale m a) :
    LinearMap.det (fderiv K (translated g σ) x).toLinearMap = 48 * m^8 := by
  have h := (packedAct g).hasFDerivAt.comp x (analytic_parameter σ hv ha).differentiableAt.hasFDerivAt
  change LinearMap.det (fderiv K ((packedAct g) ∘ parameter σ) x).toLinearMap = _
  rw [h.fderiv]
  change LinearMap.det ((packedAct g).toLinearMap.comp (fderiv K (parameter σ) x).toLinearMap) = _
  rw [LinearMap.det_comp,packedAct_det,hg,one_pow,one_mul,chart_jacobian hv ha hr he]

def ChartOn (m : K) (σ : Y K → V K) (A : Set (V K)) : Prop :=
  ∀ x ∈ A, Valid x ∧ AnalyticAt K σ (y x) ∧ Regular (pack.symm (σ (y x))) ∧
    ∀ᶠ a in 𝓝 (y x), invariant (σ a) = scale m a

theorem real_chart (μ : Measure (V ℝ)) [μ.IsAddHaarMeasure]
    {g : Fin 4 → Orbit.Small ℝ} (hg : factor g = 1) {m : ℝ} (hm : m ≠ 0)
    {σ : Y ℝ → V ℝ} {A : Set (V ℝ)} (h : ChartOn m σ A) :
    Area.Scales μ μ (translated g σ) A (ENNReal.ofReal ‖48 * m^8‖) := by
  refine Area.real_scales μ (mul_ne_zero (by norm_num) (pow_ne_zero _ hm)) ?_ ?_
  · exact fun x hx => translated_strict _ (h x hx).1 (h x hx).2.1
  · intro x hx
    obtain ⟨hv,ha,hr,he⟩ := h x hx
    exact translated_det hg hv ha hr he

theorem padic_chart {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    {g : Fin 4 → Orbit.Small ℚ_[p]} (hg : factor g = 1) {m : ℚ_[p]} (hm : m ≠ 0)
    {σ : Y ℚ_[p] → V ℚ_[p]} {A : Set (V ℚ_[p])} (h : ChartOn m σ A) :
    Area.Scales (PadicVolume.box μ Col) (PadicVolume.box μ Col)
      (translated g σ) A (ENNReal.ofReal ‖48 * m^8‖) := by
  refine Area.padic_scales μ (mul_ne_zero (by norm_num) (pow_ne_zero _ hm)) ?_ ?_
  · exact fun x hx => translated_strict _ (h x hx).1 (h x hx).2.1
  · intro x hx
    obtain ⟨hv,ha,hr,he⟩ := h x hx
    exact translated_det hg hv ha hr he

end TwoMarked.Jacobian
#print axioms TwoMarked.Jacobian.padic_chart
#print axioms TwoMarked.Jacobian.real_chart
