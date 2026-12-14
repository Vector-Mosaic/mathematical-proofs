import ProjectionBase
import PrimeTwists.CMIdealWeights

/-!
# Interchanging the two discriminant factors

The same representatives are prime to both factors. Their character
values agree after the interchange, and the split-prime action only
depends on the product of the factors.
-/

noncomputable section
namespace PrimeTwists.Varying
open scoped Classical WeierstrassCurve

variable {B : ShortCurve} {D d : ℤ}

/-- Regard the same CM class sum as a class point for the reversed pair. -/
def mirror (Y : ClassPoint B D d) : ClassPoint B d D where
  height := Y.height
  ι := Y.ι
  qD := Y.qd
  qd := Y.qD
  J := Y.J
  degree := Y.degree
  f := Y.f
  reps := Y.reps.swap
  hsum := by
    refine Eq.trans ?_ Y.hsum
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Y.reps.swap.character_apply i, ← Y.reps.character_apply i,
      Y.reps.character_swap i]
  split := by
    obtain ⟨S, hS⟩ := Y.split
    exact ⟨S, fun p hp hs h => hS p hp hs (by rwa [mul_comm D d])⟩

theorem mirror_point (Y : ClassPoint B D d) : (mirror Y).point = Y.point := rfl

theorem mirror_qD (Y : ClassPoint B D d) : (mirror Y).qD = Y.qd := rfl

theorem mirror_qd (Y : ClassPoint B D d) : (mirror Y).qd = Y.qD := rfl

theorem mirror_mirror (Y : ClassPoint B D d) : mirror (mirror Y) = Y := rfl

#print axioms mirror
#print axioms mirror_point
#print axioms mirror_qD
#print axioms mirror_qd
#print axioms mirror_mirror

end PrimeTwists.Varying
