import FTNormal
import FTGroup

/-!
# Local calculus of the translated differential

In the chart at the origin the difference of two values is analytic
near each diagonal point. Differentiate in the first variable before
restricting to the diagonal, so the center stays fixed during differentiation.
-/

noncomputable section

namespace PrimeTwists.ModularMap

open Filter
open scoped Classical WeierstrassCurve Topology

variable {W : WeierstrassCurve ℂ} {f g : ℂ → W.toAffine.Point} {z : ℂ}

theorem HolAt.analytic_dlog (hf : HolAt f z) (i : Fin 3) :
    AnalyticAt ℂ (dlog i f) z := by
  let F : ℂ × ℂ → ℂ := fun p => normPoint 1 (f p.1 - f p.2) i
  have hx : HolAt (fun p : ℂ × ℂ => f p.1) (z, z) :=
    HolAt.comp (g := Prod.fst) hf analyticAt_fst
  have hy : HolAt (fun p : ℂ × ℂ => f p.2) (z, z) :=
    HolAt.comp (g := Prod.snd) hf analyticAt_snd
  have hn : raw (f z - f z) 1 ≠ 0 := by simp [raw]
  have hF : AnalyticAt ℂ F (z, z) :=
    ((ContinuousLinearMap.proj i : Triple →L[ℂ] ℂ).analyticAt _).comp
      ((hx.sub hy).normalized hn).1
  have hdiag : AnalyticAt ℂ (fun y : ℂ => (y, y)) z := analyticAt_id.prod analyticAt_id
  let ev := ContinuousLinearMap.apply ℂ ℂ ((1, 0) : ℂ × ℂ)
  apply ((ev.analyticAt _).comp (hF.fderiv.comp (f := fun y : ℂ => (y, y)) hdiag)).congr
  filter_upwards [hdiag.continuousAt.eventually hF.eventually_analyticAt] with y hy'
  have hp := (hasDerivAt_id y).prodMk (hasDerivAt_const y y)
  exact (hy'.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun x => (x, y)) y hp).deriv.symm

theorem dlog_comp (i : Fin 3) {u : ℂ → ℂ} (hf : HolAt f (u z))
    (hu : AnalyticAt ℂ u z) :
    dlog i (f ∘ u) z = dlog i f (u z) * deriv u z := by
  have hn : raw (f (u z) - f (u z)) 1 ≠ 0 := by simp [raw]
  have ha := ((hf.sub (HolAt.const (f (u z)) (u z))).normalized hn).1
  have hd : DifferentiableAt ℂ (fun y => normPoint 1 (f y - f (u z)) i) (u z) :=
    (hasDerivAt_pi.mp ha.differentiableAt.hasDerivAt i).differentiableAt
  exact deriv_comp z hd hu.differentiableAt

theorem dlog_congr (i : Fin 3) (h : f =ᶠ[𝓝 z] g) : dlog i f z = dlog i g z := by
  unfold dlog
  apply EventuallyEq.deriv_eq
  filter_upwards [h] with y hy
  rw [hy, h.eq_of_nhds]

#print axioms HolAt.analytic_dlog
#print axioms dlog_comp
#print axioms dlog_congr

end PrimeTwists.ModularMap
