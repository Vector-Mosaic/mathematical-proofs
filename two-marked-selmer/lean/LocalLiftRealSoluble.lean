import RealCountQuartic
import LocalLiftSoluble

/-! Real quartic solubility as a sign test. -/
noncomputable section
namespace TwoMarked.LocalLift.RealPlace
open TwoMarked.Orbit TwoMarked.QuarticGap Filter Topology

def RealSoluble (B : Mat ℝ) : Prop :=
  ∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ 0 ≤ eval (firstQuartic B) x y

theorem real_soluble_iff (B : Mat ℝ) : RealSoluble B ↔ Soluble B := by
  simp only [RealSoluble,Soluble,Real.isSquare_iff]

lemma strict_direction {B : Mat ℝ} (h : disc (firstQuartic B) ≠ 0) (hs : RealSoluble B) :
    ∃ x y : ℝ, 0 < eval (firstQuartic B) x y := by
  obtain ⟨x,y,-,hn,hh⟩ := Cover.nonzero_direction h ((real_soluble_iff _).mp hs)
  exact ⟨x,y,lt_of_le_of_ne hh.nonneg hn.symm⟩

lemma real_soluble_closed : IsClosed {B | RealSoluble B} := by
  simp only [real_soluble_iff]
  exact Cover.soluble_closed

theorem real_soluble_eventually {B : Mat ℝ} (h : disc (firstQuartic B) ≠ 0) :
    ∀ᶠ B' in 𝓝 B, RealSoluble B' ↔ RealSoluble B := by
  simp only [real_soluble_iff]
  exact Cover.soluble_eventually h

end TwoMarked.LocalLift.RealPlace

#print axioms TwoMarked.LocalLift.RealPlace.real_soluble_eventually
