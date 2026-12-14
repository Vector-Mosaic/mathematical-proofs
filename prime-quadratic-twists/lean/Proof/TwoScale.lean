import TwoTower

/-!
# The coordinate functions do not depend on a common scaling
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

variable {c : ℂ} (hc : c ≠ 0)
include hc

theorem next_scale (r x : ℂ) : nextGap (c*r) (c*x) = c * nextGap r x := by
  rw [nextGap, nextGap, ← mul_sub, mul_pow, sq c, mul_assoc, mul_div_mul_left _ _ hc, mul_div_assoc]

theorem ratio_scale (r x : ℂ) : ratio (c*r) (c*x) = ratio r x := by
  rw [ratio, ratio, next_scale hc, mul_div_mul_left _ _ hc]

theorem later_scale (r x y : ℂ) : later (c*r) (c*x) (c*y) = later r x y := by
  rw [later, later, next_scale hc, next_scale hc, ratio_scale hc]

theorem last_scale (r x y z : ℂ) :
    lastRatio (c*r) (c*x) (c*y) (c*z) = lastRatio r x y z := by
  rw [lastRatio, lastRatio, next_scale hc, next_scale hc, next_scale hc, later_scale hc]

end PrimeTwists.Congruent
