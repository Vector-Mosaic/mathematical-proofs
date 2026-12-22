import GlueRegular
import JacobianCoordinates
import JacobianFamily
import SectionAtlas
import QuarticTensorDiscRegular
import QuarticGapChoices

/-! # The p-adic charts over a patch of the label space

The source indices consist of one integralizing coset and one compact
group chart. Each maps analytically by a translated chart over a translated
section. The target is the integral part of one orbit over each label.
-/

noncomputable section
open MeasureTheory Filter Topology TwoMarked.Orbit TwoMarked.Jacobian TwoMarked.SectionAtlas
open scoped ENNReal TwoMarked.Jacobian.PadicVolume TwoMarked.Comparison.PadicBox
namespace TwoMarked.Glue.Packet

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def saturation (P : Patch ℚ_[p]) (i : Fin P.n) (A : Set (Y ℚ_[p])) : Set (V ℚ_[p]) :=
  {w | LocalLift.integral (pack.symm w) ∧ ∃ a ∈ A, ∃ g : G ℚ_[p], g • P.rep i a = pack.symm w}

variable {P : Patch ℚ_[p]} {A : Set (Y ℚ_[p])} {i : Fin P.n} {Q : Set (LocalCoset p)}

theorem label_rep (i : Fin P.n) {a : Y ℚ_[p]} (ha : P.At a) :
    invariant (pack (P.rep i a)) = scale 4 a := by
  rw [Patch.rep,LinearEquiv.apply_symm_apply]
  exact (ha.he i).self_of_nhds

theorem unique_label {a b : Y ℚ_[p]} (ha : P.At a) (hb : P.At b)
    {g h : G ℚ_[p]} (he : g • P.rep i a = h • P.rep i b) : a = b := by
  apply scale_injective (F := ℚ_[p]) (by norm_num : (4 : ℚ_[p]) ≠ 0)
  rw [← label_rep i ha,← label_rep i hb,← label_point g (P.rep i a),
    ← label_point h (P.rep i b),he]

theorem regular_disc {a : Y ℚ_[p]} (ha : P.At a) (i : Fin P.n) :
    QuarticGap.disc (QuarticGap.quarticOf (P.rep i a) 0) ≠ 0 := by
  have h := label_rep i ha
  rw [invariant_pack] at h
  have he : Orbit.label (P.rep i a) = params a := by
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1)
      (Prod.ext (congrFun h 2) (congrFun h 3)))
  rw [QuarticGap.disc_quarticOf_regular he ha.good.1 ha.good.2]
  exact mul_ne_zero (by norm_num) ha.good.1

theorem finite_choices {a : Y ℚ_[p]} (ha : P.At a) (hi : LocalLift.integral (P.rep i a)) :
    (choices (P.rep i a)).Finite :=
  QuarticGap.finite_choices hi (regular_disc ha i)

def shifted (σ : Y ℚ_[p] → V ℚ_[p]) (q : LocalCoset p) : Y ℚ_[p] → V ℚ_[p] :=
  (packedAct (G.repr (rep q)).val) ∘ σ

theorem shifted_eq (σ : Y ℚ_[p] → V ℚ_[p]) (q : LocalCoset p) (a : Y ℚ_[p]) :
    shifted σ q a = pack (rep q • pack.symm (σ a)) := by
  rw [shifted, Function.comp_apply, packed_action, ← project_smul, G.project_repr]

def chartMap (c : ι → G' ℚ_[p]) (σ : Y ℚ_[p] → V ℚ_[p])
    (k : ↥Q × ι) : V ℚ_[p] → V ℚ_[p] :=
  translated (c k.2).val (shifted σ k.1.val)

variable {U : Set (Z ℚ_[p])} (c : ι → G' ℚ_[p])

theorem shifted_chart (hv : ∀ u ∈ U, ∀ i, 1 + u i 0 ≠ 0)
    (hs : ∀ a ∈ A, P.At a) (i : Fin P.n) (q : LocalCoset p) :
    ChartOn 4 (shifted (P.σ i) q) (source U A) := by
  intro x hx
  have h := hs _ hx.2
  refine ⟨hv _ hx.1,?_,?_,?_⟩
  · exact (ContinuousLinearMap.analyticAt _ _).comp (h.analytic i)
  · rw [shifted, Function.comp_apply, packed_action,LinearEquiv.symm_apply_apply]
    exact regular_point _ (h.regular i)
  · filter_upwards [h.he i] with a ha
    rw [shifted_eq, label_point,LinearEquiv.apply_symm_apply,ha]

/-- Agreement of an atlas with the SL₂ chart in each slot. -/
def Represents (E : ι × ↥U ≃ ↥(K p)) : Prop :=
  ∀ k u (B : Mat ℚ_[p]), (E (k,u)).val • B =
    c k • transform (fun i => chart (u.val i)) B

theorem chart_eq {E : ι × ↥U ≃ ↥(K p)} (hE : Represents c E) (i : Fin P.n)
    (q : ↥Q) (k : ι) (x : V ℚ_[p]) (hx : z x ∈ U) :
    chartMap c (P.σ i) (q,k) x =
      pack (point E q (k,⟨z x,hx⟩) • P.rep i (y x)) := by
  rw [point, mul_smul, hE, chartMap, translated, packed_action, parameter, shifted_eq,
    LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem chart_scales (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    (hv : ∀ u ∈ U, ∀ i, 1 + u i 0 ≠ 0) (hs : ∀ a ∈ A, P.At a)
    (i : Fin P.n) (k : ↥Q × ι) :
    Area.Scales (coordMeasure μ Col) (coordMeasure μ Col)
      (chartMap c (P.σ i) k) (source U A) (ENNReal.ofReal ‖48 * (4 : ℚ_[p])^8‖) :=
  padic_chart μ (c k.2).property (by norm_num : (4 : ℚ_[p]) ≠ 0) (shifted_chart hv hs i _)

end TwoMarked.Glue.Packet

