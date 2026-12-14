import FCBase
import ECNorm
import TwoProof

/-!
# Markings on the genus-one curve of level eleven

Keep the x-coordinates of the first five multiples, normalized so
the first two coordinates become 0 and 1. Work also over the
residue field at 103.
-/

noncomputable section
namespace PrimeTwists.Marked11
open Elliptic Elliptic.Specialize Canonical TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical NumberField WeierstrassCurve nonZeroDivisors


def E : ShortCurve := ⟨-432,8208,by norm_num⟩

def base (K : Type) [Field K] : WeierstrassCurve K := ⟨0,0,0,-432,8208⟩

variable {K : Type} [Field K] [DecidableEq K] {W V : WeierstrassCurve K}
  [W.IsElliptic] [V.IsElliptic]

def ratio (T : W.toAffine.Point) (X : K) : K :=
  (X - T.xCoord) / ((2 • T).xCoord - T.xCoord)

def gap (T : W.toAffine.Point) (j : ℕ) := ratio T (j • T).xCoord

def mark (T : W.toAffine.Point) : K × K := (gap T 3, gap T 4)

def valid (a b : K) : Prop :=
  a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b ∧
    b^2*a^2 - (1-3*b+4*b^2)*a + b^3 = 0

def x11 (_a b : K) : K := 36*(1-b)-12
def y11 (a b : K) : K := 108*((2*b^2*a-1+3*b-4*b^2)/(1-b))

def paint (a b : K) : (base K).toAffine.Point :=
  if h : (base K).toAffine.Nonsingular (x11 a b) (y11 a b) then
    .some _ _ h else 0

def out (T : W.toAffine.Point) : (base K).toAffine.Point :=
  5 • paint (gap T 3) (gap T 4)

def c4 (a b : K) := b*a^2/(1-a)
def cfB (a b : K) := (a - c4 a b)/2
def cfA (a b : K) := (cfB a b)^2/c4 a b - 1
def poly (a b e : K) := e^3 + cfA a b * e^2 + cfB a b * e + c4 a b/4
def veluX (a b e x : K) := x + (3*e^2 + 2*cfA a b * e + cfB a b)/(x-e)
def stepCoord (a b e x : K) :=
  (veluX a b e x - veluX a b e 0) / (veluX a b e 1 - veluX a b e 0)

def stepPair (ab : K × K) (e : K) : K × K :=
  (stepCoord ab.1 ab.2 e ab.1, stepCoord ab.1 ab.2 e ab.2)

end PrimeTwists.Marked11
