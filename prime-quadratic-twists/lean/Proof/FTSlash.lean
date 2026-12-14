import FTLocal
import TauCeti.Analysis.Complex.Periodic

/-!
# The weight-two slash action and the cusp parameter

Pulling the map back by a positive-determinant matrix multiplies each
component of the differential by the derivative of the Möbius transformation.
Near the cusp the derivative of the q-parameter supplies a vanishing factor.
-/

noncomputable section

namespace PrimeTwists.ModularMap

open Filter Topology UpperHalfPlane
open scoped Classical WeierstrassCurve ModularForm MatrixGroups

variable {W : WeierstrassCurve ℂ} {f : ℍ → W.toAffine.Point}

private def mob (g : GL (Fin 2) ℝ) (z : ℂ) : ℂ := (g • ofComplex z : ℍ)

private theorem mob_apply (g : GL (Fin 2) ℝ) (τ : ℍ) :
    mob g τ = ((g • τ : ℍ) : ℂ) := by
  rw [mob, ofComplex_apply]

private theorem analytic_mob (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (τ : ℍ) :
    AnalyticAt ℂ (mob g) (τ : ℂ) := by
  have hd : DifferentiableOn ℂ (mob g) {z : ℂ | 0 < z.im} := by
    intro z hz
    exact (hasStrictDerivAt_smul (g := g) hg ⟨z, hz⟩).hasDerivAt.differentiableAt.differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ.im_pos)

private theorem comp_mob (f : ℍ → W.toAffine.Point) (g : GL (Fin 2) ℝ) :
    (fun τ : ℍ ↦ f (g • τ)) ∘ ofComplex = (f ∘ ofComplex) ∘ mob g := by
  funext z
  simp only [Function.comp_apply, mob, ofComplex_apply]

/-- Precomposition by a positive-determinant matrix preserves holomorphy. -/
theorem Hol.smul (hf : Hol f) (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) :
    Hol (fun τ : ℍ ↦ f (g • τ)) := by
  intro τ
  rw [comp_mob]
  have h : HolAt (f ∘ ofComplex) (mob g τ) := by rw [mob_apply]; exact hf _
  exact h.comp (g := mob g) (analytic_mob g hg τ)

/-- The translated differential transforms by the weight-two slash action. -/
theorem diff_slash (hf : Hol f) (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) (i : Fin 3) :
    (diff i f ∣[(2 : ℤ)] g) = diff i (fun τ : ℍ ↦ f (g • τ)) := by
  funext τ
  have hu := analytic_mob g hg τ
  have hf' : HolAt (f ∘ ofComplex) (mob g τ) := by rw [mob_apply]; exact hf _
  have hd : deriv (mob g) τ = ((g.det.val : ℝ) : ℂ) / denom g τ ^ 2 :=
    (hasStrictDerivAt_smul (g := g) hg τ).hasDerivAt.deriv
  rw [ModularForm.slash_apply_of_det_pos 2 (g := g) hg, abs_of_pos hg]
  unfold diff
  rw [comp_mob, dlog_comp i hf' hu, hd, mob_apply]
  push_cast
  field_simp [denom_ne_zero g τ]

private theorem HolAt.nearby {u : ℂ → W.toAffine.Point} {x : ℂ} (hu : HolAt u x) :
    ∀ᶠ z in 𝓝 x, HolAt u z := by
  obtain ⟨r, hr, h⟩ := hu
  filter_upwards [hr.eventually_analyticAt, h.eventually_nhds] with y hy he
  exact ⟨r, hy, he⟩

private theorem cusp_germ {u : ℂ → W.toAffine.Point} {a : ℝ}
    (he : ∀ᶠ z in atImInfty, f z = u (Function.Periodic.qParam a (z : ℂ))) :
    ∀ᶠ τ : ℍ in atImInfty, f ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)] u ∘ Function.Periodic.qParam a := by
  obtain ⟨A, hA⟩ := (atImInfty_mem _).mp he
  have ht : Tendsto (fun z : ℍ ↦ z.im) atImInfty atTop := tendsto_comap
  filter_upwards [ht.eventually (eventually_gt_atTop A)] with τ hτ
  have hnear : ∀ᶠ z : ℂ in 𝓝 (τ : ℂ), A < z.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hτ
  filter_upwards [hnear, eventuallyEq_coe_comp_ofComplex τ.im_pos] with z hz heq
  change ((ofComplex z : ℍ) : ℂ) = z at heq
  have hb : A ≤ (ofComplex z).im := by
    change A ≤ ((ofComplex z : ℍ) : ℂ).im
    rw [heq]
    exact hz.le
  exact (hA _ hb).trans (congrArg (u ∘ Function.Periodic.qParam a) heq)

/-- A map given by a holomorphic chart in the cusp parameter has
vanishing differential at infinity. -/
theorem diff_zero_at_infty {n : ℕ} (hn : n ≠ 0)
    (h : ∃ u : ℂ → W.toAffine.Point, HolAt u 0 ∧
      ∀ᶠ z in atImInfty, f z = u (Function.Periodic.qParam (n : ℝ) (z : ℂ))) (i : Fin 3) :
    Tendsto (diff i f) atImInfty (𝓝 0) := by
  obtain ⟨u, hu, he⟩ := h
  have hq := qParam_tendsto_atImInfty (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hd := ((hu.analytic_dlog i).continuousAt.tendsto.comp hq).mul
    (hq.mul_const (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ)))
  rw [zero_mul, mul_zero] at hd
  refine hd.congr' ?_
  filter_upwards [cusp_germ he, hq.eventually hu.nearby] with τ hτ hhol
  unfold diff
  rw [dlog_congr i hτ, dlog_comp i hhol (Function.Periodic.differentiable_qParam.analyticAt _),
    TauCeti.Periodic.deriv_qParam]
  simp only [Function.comp_apply, Complex.ofReal_natCast]

#print axioms Hol.smul
#print axioms diff_slash
#print axioms diff_zero_at_infty

end PrimeTwists.ModularMap
