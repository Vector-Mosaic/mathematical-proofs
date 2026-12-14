import ThirtyTwo
import ECCharts

/-!
# Cyclic coordinates in the tower of two-isogenies
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

/-- The change of abscissa across a two-isogeny. We measure
abscissas relative to the next point of order two. A common
nonzero factor may be present when the model is changed. -/
def nextGap (r x : ℂ) : ℂ := (x - r)^2 / x

/-- Level-eight coordinate. -/
def ratio (r x : ℂ) : ℂ := nextGap r x / r

/-- Following one arrow and then taking the level-eight coordinate. -/
def later (r x y : ℂ) : ℂ := ratio (nextGap r x) (nextGap r y)

/-- Following two arrows. -/
def lastRatio (r x y z : ℂ) : ℂ :=
  later (nextGap r x) (nextGap r y) (nextGap r z)

variable (W : WeierstrassCurve ℂ) (T : W.toAffine.Point)

/-- The abscissa of kT translated by that of mT. -/
def gap (k m : ℕ) : ℂ := (k • T).xCoord - (m • T).xCoord

def t8 : ℂ := ratio (gap W T 2 4) (gap W T 1 4)

def t16 : ℂ := later (gap W T 4 8) (gap W T 2 8) (gap W T 1 8)

def t32 : ℂ :=
  lastRatio (gap W T 8 16) (gap W T 4 16) (gap W T 2 16) (gap W T 1 16)

def x32 : ℂ := t16 W (2 • T) / 4

def y32 : ℂ :=
  (t16 W (2 • T) + 4) * t16 W (2 • T) * (t8 W (4 • T) - 4) /
    (8 * t32 W T * (t8 W (4 • T) + 4))

/-- Compatibility of the three consecutive level-eight coordinates. -/
structure Tower (u v w : ℂ) : Prop where
  first : u ≠ 0
  middle : v ≠ 0
  last : w ≠ 0
  left : u * v^2 = (u + 4)^2
  right : v * w^2 = (v + 4)^2

end PrimeTwists.Congruent
