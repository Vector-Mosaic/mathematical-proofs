import FTTau
import FTRemove
import FTTransform
import FTExp

/-!
# Extension of the parameter at each cusp

All charts evaluated on the same analytic tuple are analytic on one
common disk. Choose a chart nonzero at one point of this disk. The
identity theorem keeps its germ nonzero, so the punctured disk can
be shrunk until the chart represents the parameter throughout.
-/

noncomputable section
namespace PrimeTwists.ModularMap

open Elliptic.Specialize Hecke Filter UpperHalfPlane Function
open scoped Classical WeierstrassCurve Topology UpperHalfPlane MatrixGroups

variable {B : ShortCurve} {n : ℕ}

private theorem q_tends {w : ℝ} (hw : 0 < w) :
    Tendsto (fun τ : ℍ => Periodic.qParam w (τ : ℂ)) atImInfty (𝓝[≠] (0 : ℂ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨qParam_tendsto_atImInfty hw,
    Eventually.of_forall fun τ => Periodic.qParam_ne_zero (τ : ℂ)⟩

/-- Every sufficiently small nonzero q has a lift at which a prescribed
eventual property of the upper half-plane holds. -/
private theorem q_lifts {w : ℝ} (hw : 0 < w) {A : ℍ → Prop}
    (h : ∀ᶠ τ in atImInfty, A τ) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∃ τ : ℍ, Periodic.qParam w (τ : ℂ) = q ∧ A τ := by
  have ht := tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hw)
  have hsmall : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖q‖ < 1 := by
    exact eventually_of_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos))
      fun _ hq => mem_ball_zero_iff.mp hq
  filter_upwards [ht.eventually h, hsmall, eventually_mem_nhdsWithin] with q ha hq hne
  have him := Periodic.im_invQParam_pos_of_norm_lt_one hw hq hne
  refine ⟨ofComplex (Periodic.invQParam w q), ?_, ha⟩
  rw [ofComplex_apply_of_im_pos him]
  exact Periodic.qParam_right_inv hw.ne' hne

/-- One common disk of analyticity for the tuple suffices, even if the
set of polynomial charts is infinite. -/
theorem surviving_chart (S : Set Chart) {r : ℂ → Fin 7 → ℂ} (hr : AnalyticAt ℂ r 0)
    (h : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∃ c ∈ S, atTriple c (r q) ≠ 0) :
    ∃ c ∈ S, ∀ᶠ q in 𝓝[≠] (0 : ℂ), atTriple c (r q) ≠ 0 := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hr.eventually_analyticAt
  have hb : ∀ᶠ q in 𝓝[≠] (0 : ℂ), q ∈ Metric.ball 0 ε :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε)
  obtain ⟨z,hz,c,hc,hne⟩ := (hb.and h).exists
  have ha : AnalyticOnNhd ℂ (atTriple c ∘ r) (Metric.ball 0 ε) :=
    fun q hq => (analytic_atTriple c (r q)).comp (he hq)
  have h0 := Metric.mem_ball_self (x := (0 : ℂ)) hε
  refine ⟨c,hc,?_⟩
  rcases (ha 0 h0).eventually_eq_zero_or_eventually_ne_zero with heq | hne'
  · have heq' := ha.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := (0 : Triple)))
      (convex_ball _ _).isPreconnected h0 heq
    exact (hne (heq' hz)).elim
  · exact hne'

/-- For each transform by SL₂(ℤ), the parameter factors near infinity
through a holomorphic map at zero in the level-n q-coordinate. -/
theorem atTau_cusp (P : Parameter B n) (hn : n ≠ 0) (γ : SL(2, ℤ)) :
    ∃ u : ℂ → (B.model⁄ℂ).toAffine.Point, HolAt u 0 ∧
      ∀ᶠ τ : ℍ in atImInfty, atTau P (γ • τ) = u (Periodic.qParam (n : ℝ) (τ : ℂ)) := by
  obtain ⟨r,hr,he⟩ := tuple_exp hn (γ 1 0) (γ 1 1)
  have hw : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hlift := q_lifts hw (Eventually.of_forall he)
  have cover : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∃ c ∈ P.charts, atTriple c (r q) ≠ 0 := by
    filter_upwards [hlift] with q hq
    obtain ⟨τ,rfl,hτ⟩ := hq
    rw [hτ]
    exact P.covers _ _ (atTau_sl_order hn γ τ)
  obtain ⟨c,hc,hne⟩ := surviving_chart P.charts hr cover
  have show_value : ∀ᶠ τ : ℍ in atImInfty,
      Represents (atTau P (γ • τ)) (atTriple c (r (Periodic.qParam (n : ℝ) (τ : ℂ)))) := by
    filter_upwards [(q_tends hw).eventually hne] with τ hnon
    rw [he] at hnon
    rw [atTau_sl P hn γ τ, he]
    exact P.regular _ _ (atTau_sl_order hn γ τ) c hc hnon
  have represented : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∃ X : (B.model⁄ℂ).toAffine.Point,
      Represents X ((atTriple c ∘ r) q) := by
    filter_upwards [q_lifts hw show_value] with q hq
    obtain ⟨τ,rfl,hτ⟩ := hq
    exact ⟨_, hτ⟩
  obtain ⟨u,hu,hrep⟩ := remove ((analytic_atTriple c (r 0)).comp hr) represented
  refine ⟨u,hu,?_⟩
  filter_upwards [show_value, (q_tends hw).eventually hrep] with τ hτ huτ
  exact hτ.unique huτ

#print axioms surviving_chart
#print axioms atTau_cusp

end PrimeTwists.ModularMap
