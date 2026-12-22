import LocalLiftRoot
import LocalLiftRegular
import QuarticGapLocal
import Comparison

/-! Actual finite-place weights for the integral tensor adeles. -/
noncomputable section
open scoped Classical TwoMarked.Comparison.PadicBox
namespace TwoMarked.LocalLift
open Orbit QuarticGap Filter Topology MeasureTheory

variable {p : ℕ} [Fact p.Prime]

def padicMatrix (z : Slots → ℤ_[p]) : Mat ℚ_[p] := matrixOf (algebraMap ℤ_[p] ℚ_[p]) z

theorem integral_padicMatrix (z : Slots → ℤ_[p]) : integral (padicMatrix z) :=
  fun i j => (z (i,j)).norm_le_one

theorem continuous_padicMatrix : Continuous (padicMatrix (p:=p)) :=
  matrix_continuous (φ:=algebraMap ℤ_[p] ℚ_[p]) continuous_subtype_val

def regular (z : Slots → ℤ_[p]) : Prop := disc (firstQuartic (padicMatrix z)) ≠ 0

theorem open_regular : IsOpen {z : Slots → ℤ_[p] | regular z} :=
  isOpen_ne_fun (ContinuousQuartic.continuous_firstQuartic.comp continuous_padicMatrix).disc
    continuous_const

lemma choices_pos {z : Slots → ℤ_[p]} (h : regular z) :
    0 < (Glue.choices (padicMatrix z)).ncard :=
  (Set.ncard_pos (finite_choices (integral_padicMatrix z) h)).mpr
    ⟨Glue.localClass 1,Glue.choices_one.mpr (integral_padicMatrix z)⟩

/-- For unrestricted use take accept = fun _ => True. For the strict and
complementary tests take the identity and negation respectively. The
clopen set L is the tensor pullback of the allowed label cylinder. -/
def finiteWeight (L : Set (Slots → ℤ_[p])) (accept : Prop → Prop) (z : Slots → ℤ_[p]) : ℝ :=
  if regular z ∧ z ∈ L ∧ Soluble (padicMatrix z) ∧ accept (HasRoot (padicMatrix z))
  then 1 / ((Glue.choices (padicMatrix z)).ncard : ℝ) else 0

variable {L : Set (Slots → ℤ_[p])} (accept : Prop → Prop)

theorem finiteWeight_bounds (L : Set (Slots → ℤ_[p])) (z : Slots → ℤ_[p]) :
    0 ≤ finiteWeight L accept z ∧ finiteWeight L accept z ≤ 1 := by
  unfold finiteWeight
  split
  · rename_i h
    have hc : 1 ≤ ((Glue.choices (padicMatrix z)).ncard : ℝ) := by
      exact_mod_cast (show 1 ≤ _ from choices_pos h.1)
    exact ⟨by positivity,by rw [one_div];exact inv_le_one_of_one_le₀ hc⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem finiteWeight_eventually (hL : IsClopen L) {z : Slots → ℤ_[p]} (hz : regular z) :
    ∀ᶠ z' in 𝓝 z, finiteWeight L accept z' = finiteWeight L accept z := by
  have he : ∀ᶠ z' in 𝓝 z, z' ∈ L ↔ z ∈ L := by
    by_cases h : z ∈ L
    · exact (hL.isOpen.eventually_mem h).mono fun _ h' => iff_of_true h' h
    · exact (hL.isClosed.isOpen_compl.eventually_mem h).mono fun _ h' => iff_of_false h' h
  have ht := continuous_padicMatrix.continuousAt (x:=z)
  have hs := ht.tendsto.eventually (padic_soluble_eventually (B:=padicMatrix z) hz)
  have hr := ht.tendsto.eventually (hasRoot_eventually (B:=padicMatrix z) hz)
  have hc := ht.tendsto.eventually (choices_locally_constant (integral_padicMatrix z) hz)
  filter_upwards [he,hs,hr,hc,open_regular.eventually_mem hz] with z' hl hq hu hm hn
  simp only [finiteWeight,show regular z' from hn,hz,hl,hq,hu,hm]

theorem finiteWeight_continuousAt (hL : IsClopen L) {z : Slots → ℤ_[p]} (hz : regular z) :
    ContinuousAt (finiteWeight L accept) z :=
  continuousAt_const.congr_of_eventuallyEq (finiteWeight_eventually accept hL hz)

theorem finiteWeight_measurable (hL : IsClopen L) : Measurable (finiteWeight L accept) := by
  let S := {z : Slots → ℤ_[p] | regular z}
  have hc : ContinuousOn (finiteWeight L accept) S :=
    fun _ hz => (finiteWeight_continuousAt accept hL hz).continuousWithinAt
  have he : S.piecewise (finiteWeight L accept) (fun _ => 0) = finiteWeight L accept := by
    funext z
    by_cases hz : z ∈ S
    · exact Set.piecewise_eq_of_mem _ _ _ hz
    · rw [Set.piecewise_eq_of_notMem _ _ _ hz]
      simp [finiteWeight,show ¬regular z from hz]
  rw [← he]
  exact hc.measurable_piecewise continuousOn_const open_regular.measurableSet

theorem finiteWeight_valid (hL : IsClopen L) (μ : Measure (Slots → ℤ_[p]))
    [μ.IsAddHaarMeasure] : Comparison.Valid μ (finiteWeight L accept) := by
  refine ⟨finiteWeight_measurable accept hL,finiteWeight_bounds accept L,?_⟩
  filter_upwards [ae_padic_regular μ] with z hz
  exact finiteWeight_continuousAt accept hL (hz 0)

end TwoMarked.LocalLift

#print axioms TwoMarked.LocalLift.finiteWeight_valid
