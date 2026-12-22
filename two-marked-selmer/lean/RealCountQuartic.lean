import RealCountQuarticRing
import TransferenceQuartic

/-! # Continuity of the four quartics on real tensors -/
noncomputable section
namespace TwoMarked.RealCount
open QuarticGap Orbit

abbrev ContinuousQ {X : Type} [TopologicalSpace X] (f : X → Q ℝ) :=
  ContinuousQuartic.ContinuousQ f

lemma continuous_firstQuartic : ContinuousQ (firstQuartic (K:=ℝ)) :=
  ContinuousQuartic.continuous_firstQuartic

lemma continuous_quarticOf (i : Fin 4) :
    ContinuousQ (fun B : Mat ℝ => quarticOf B i) :=
  ContinuousQuartic.continuous_quarticOf i

end TwoMarked.RealCount
