import FTBase

/-!
# Removing common vanishing in homogeneous coordinates

Factor the analytic vector as a power of the local parameter times a
nonvanishing vector. On a punctured neighbourhood this preserves the
projective class. The homogeneous equation is closed, and at the center
its nonzero solution gives a point even if the last coordinate vanishes.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Filter WeierstrassCurve WeierstrassCurve.Projective
open scoped Classical WeierstrassCurve WeierstrassCurve.Projective Topology

variable {W : WeierstrassCurve ℂ} {r : ℂ → Triple}

private theorem rep_nonzero {P : W.toAffine.Point} {x : Triple} (h : Represents P x) :
    x ≠ 0 := by
  by_cases hp : P = 0
  · subst P
    exact fun he => (Represents.zero.mp h).2.1 (congrFun he 1)
  · exact fun he => ((Represents.of_ne_zero hp).mp h).2.2 (congrFun he 2)

/-- The common order of vanishing is finite because a representative on
the punctured neighbourhood cannot be the zero vector. -/
theorem remove_factor (hr : AnalyticAt ℂ r 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ P : W.toAffine.Point, Represents P (r z)) :
    ∃ (m : ℕ) (s : ℂ → Triple), AnalyticAt ℂ s 0 ∧ s 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), r z = z ^ m • s z := by
  have hne : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), r z = 0 := by
    intro hz
    obtain ⟨z, ⟨P, hP⟩, he⟩ := (h.and (eventually_nhdsWithin_of_eventually_nhds hz)).exists
    exact rep_nonzero hP he
  simpa only [sub_zero] using hr.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hne

private theorem equation_closed (W : WeierstrassCurve ℂ) :
    IsClosed {x : Triple | W.toProjective.Equation x} := by
  simp only [Projective.equation_iff]
  exact isClosed_eq (by fun_prop) continuous_const

private theorem rep_equation {P : W.toAffine.Point} {x : Triple} (h : Represents P x) :
    W.toProjective.Equation x := by
  have hn : W.toProjective.Nonsingular x := by
    rw [← Projective.nonsingularLift_iff, ← Represents.iff_class.mp h]
    exact P.toProjective.nonsingular
  exact hn.1

private theorem rep_of_equation [W.IsElliptic] {x : Triple} (hx : x ≠ 0)
    (he : W.toProjective.Equation x) :
    ∃ P : W.toAffine.Point, Represents P x := by
  have hn := (Projective.equation_iff_nonsingular_of_ne_zero hx).mp he
  let Q : W.toProjective.Point := .mk ((Projective.nonsingularLift_iff _).mpr hn)
  let e := Projective.Point.toAffineAddEquiv W.toProjective
  refine ⟨e Q, Represents.iff_class.mpr ?_⟩
  change (e.symm (e Q)).point = ⟦x⟧
  rw [e.symm_apply_apply]

/-- A punctured analytic family of homogeneous representatives extends
to a holomorphic map into the curve, including at a pole of affine coordinates. -/
theorem remove [W.IsElliptic] (hr : AnalyticAt ℂ r 0)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ P : W.toAffine.Point, Represents P (r z)) :
    ∃ u : ℂ → W.toAffine.Point, HolAt u 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), Represents (u z) (r z) := by
  obtain ⟨m, s, hs, hs0, he⟩ := remove_factor hr h
  have hrep : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ P : W.toAffine.Point,
      Represents P (r z) ↔ Represents P (s z) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds he,
      self_mem_nhdsWithin] with z hz hz0
    intro P
    have hn : z ≠ 0 := hz0
    rw [Represents.iff_class, Represents.iff_class, hz,
      Projective.smul_eq _ (isUnit_iff_ne_zero.mpr (pow_ne_zero m hn))]
  have hex : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ P : W.toAffine.Point, Represents P (s z) := by
    filter_upwards [h, hrep] with z ⟨P, hp⟩ hiff using ⟨P, (hiff P).mp hp⟩
  have hzero : W.toProjective.Equation (s 0) :=
    (equation_closed W).mem_of_tendsto (hs.continuousAt.continuousWithinAt.tendsto
      (s := {0}ᶜ)) (hex.mono fun _ hP => rep_equation hP.choose_spec)
  let u (z : ℂ) : W.toAffine.Point :=
    if h : ∃ P : W.toAffine.Point, Represents P (s z) then h.choose else 0
  have hu : ∀ᶠ z in 𝓝 (0 : ℂ), Represents (u z) (s z) := by
    filter_upwards [eventually_nhdsWithin_iff.mp hex] with z hz
    have hx : ∃ P : W.toAffine.Point, Represents P (s z) := by
      by_cases hz0 : z = 0
      · subst z
        exact rep_of_equation hs0 hzero
      · exact hz hz0
    rw [show u z = hx.choose from dite_eq_left hx]
    exact hx.choose_spec
  refine ⟨u, ⟨s, hs, hu⟩, ?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hu, hrep] with z hz hiff
  exact (hiff _).mpr hz

#print axioms remove_factor
#print axioms remove

end PrimeTwists.ModularMap
