import JacobianLinearHaar
import JacobianMass

/-! # Local nonlinear change of variables over ℚₚ

Normalize the derivative to the identity. A strict derivative then supplies
an exact isometry of sufficiently small balls. Only the removed linear map
contributes a factor to the resulting volume.
-/

open MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian.PadicVolume

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
  {I : Type} [Fintype I]

theorem equiv_image (e : (I → ℚ_[p]) ≃L[ℚ_[p]] (I → ℚ_[p]))
    {s : Set (I → ℚ_[p])} (hs : MeasurableSet s) :
    box μ I (e '' s) = ENNReal.ofReal ‖LinearMap.det e.toLinearEquiv.toLinearMap‖ *
      box μ I s := by
  classical
  have h : e '' s = e.symm ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa using hx
    · intro hy
      exact ⟨e.symm y,hy,e.apply_symm_apply y⟩
  have hd : LinearMap.det (e.toLinearEquiv.symm : (I → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p])) ≠ 0 :=
    e.toLinearEquiv.symm.isUnit_det'.ne_zero
  rw [h, ← Measure.map_apply e.symm.continuous.measurable hs]
  change ((box μ I).map (e.toLinearEquiv.symm : (I → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p]))) s = _
  rw [map_linear μ _ hd, LinearEquiv.det_coe_symm,inv_inv, _root_.smul_apply,smul_eq_mul]

theorem local_image {f : (I → ℚ_[p]) → (I → ℚ_[p])} {x : I → ℚ_[p]}
    {D : (I → ℚ_[p]) →L[ℚ_[p]] (I → ℚ_[p])}
    (h : HasStrictFDerivAt f D x) (hd : LinearMap.det D.toLinearMap ≠ 0) :
    ∃ r > 0, InjOn f (ball x r) ∧ ContinuousOn f (ball x r) ∧
      ∀ ⦃s⦄, s ⊆ ball x r → MeasurableSet s →
        box μ I (f '' s) = ENNReal.ofReal ‖LinearMap.det D.toLinearMap‖ * box μ I s := by
  let e := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hd)).toContinuousLinearEquiv
  let g := fun y => e.symm (f y)
  have hh : HasStrictFDerivAt g (ContinuousLinearMap.id ℚ_[p] (I → ℚ_[p])) x := by
    have he : e.symm.toContinuousLinearMap.comp D = ContinuousLinearMap.id ℚ_[p] (I → ℚ_[p]) := by
      apply ContinuousLinearMap.ext
      intro y
      change e.symm (D y) = y
      rw [show D y = e y from (LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hd) _).symm,e.symm_apply_apply]
    rw [← he]
    exact e.symm.hasStrictFDerivAt.comp x h
  obtain ⟨r,hr,ho,hi⟩ := Ultra.ball_isometry hh
  obtain ⟨hc,hg⟩ := Ultra.continuous_dist hi
  have he : f = e ∘ g := by ext y; simp [g]
  rw [he]
  refine ⟨r,hr,e.injective.injOn.comp hg (mapsTo_univ _ _), e.continuous.comp_continuousOn hc,?_⟩
  intro s hsub hs
  have hm := hs.image_of_continuousOn_injOn (hc.mono hsub) (hg.mono hsub)
  rw [Set.image_comp, equiv_image μ e hm, Ultra.image_ball _ ho hi hs hsub]
  rw [show e.toLinearEquiv.toLinearMap = D.toLinearMap from LinearMap.coe_equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hd)]

end TwoMarked.Jacobian.PadicVolume
