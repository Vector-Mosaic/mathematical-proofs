import JacobianWeighted
import JacobianPadic

/-! # Area theorem for strictly differentiable charts of constant Jacobian -/
open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian.Area

theorem real_scales {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {A : Set E} {f : E → E} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ x ∈ A, HasStrictFDerivAt f (fderiv ℝ f x) x)
    (hj : ∀ x ∈ A, LinearMap.det (fderiv ℝ f x).toLinearMap = c) :
    Scales μ μ f A (ENNReal.ofReal ‖c‖) := by
  have hcont : ContinuousOn f A := fun x hx => (h x hx).continuousAt.continuousWithinAt
  refine ⟨hcont, fun x hx => ?_⟩
  have hd := isUnit_iff_ne_zero.mpr ((hj x hx).trans_ne hc)
  let e := (LinearMap.equivOfIsUnitDet hd).toContinuousLinearEquiv
  have he : e.toContinuousLinearMap = fderiv ℝ f x := by
    apply ContinuousLinearMap.ext
    exact fun y => LinearMap.equivOfIsUnitDet_apply hd y
  have h' : HasStrictFDerivAt f e.toContinuousLinearMap x := by rw [he]; exact h x hx
  let u := h'.toOpenPartialHomeomorph f
  have hi : InjOn f (A ∩ u.source) := u.injOn.mono inter_subset_right
  refine ⟨u.source,u.open_source,h'.mem_toOpenPartialHomeomorph_source,hi,?_⟩
  intro s hs hm
  have sub : s ⊆ A := hs.trans inter_subset_left
  refine ⟨hm.image_of_continuousOn_injOn (hcont.mono sub) (hi.mono hs),?_⟩
  have hfs (z) (hz : z ∈ s) : HasFDerivWithinAt f (fderiv ℝ f z) s z :=
    (h z (sub hz)).hasFDerivAt.hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ hm hfs (hi.mono hs),
    ← setLIntegral_const]
  refine setLIntegral_congr_fun hm (fun z hz => ?_)
  change ENNReal.ofReal |LinearMap.det (fderiv ℝ f z).toLinearMap| = _
  rw [hj z (sub hz),Real.norm_eq_abs]

theorem padic_scales {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
    (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure] {I : Type} [Fintype I]
    {A : Set (I → ℚ_[p])} {f : (I → ℚ_[p]) → (I → ℚ_[p])} {c : ℚ_[p]} (hc : c ≠ 0)
    (h : ∀ x ∈ A, HasStrictFDerivAt f (fderiv ℚ_[p] f x) x)
    (hj : ∀ x ∈ A, LinearMap.det (fderiv ℚ_[p] f x).toLinearMap = c) :
    Scales (PadicVolume.box μ I) (PadicVolume.box μ I) f A (ENNReal.ofReal ‖c‖) := by
  refine ⟨fun x hx => (h x hx).continuousAt.continuousWithinAt,fun x hx => ?_⟩
  obtain ⟨r,hr,hi,hh,he⟩ := PadicVolume.local_image μ (h x hx) ((hj x hx).trans_ne hc)
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,hi.mono inter_subset_right,?_⟩
  intro s hs hm
  have sub := hs.trans inter_subset_right
  refine ⟨hm.image_of_continuousOn_injOn (hh.mono sub) (hi.mono sub),?_⟩
  rw [he sub hm,hj x hx]

end TwoMarked.Jacobian.Area
