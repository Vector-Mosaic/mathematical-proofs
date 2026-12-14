import HAnalytic
import HGroup

/-!
# The differential of a map with values in an elliptic curve

Use all three coordinates, normalized by the middle one at the origin.
At each parameter, translate the current value to the origin and take
the first derivative there. No choice of invariant differential or
period normalization is needed.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Hecke Filter UpperHalfPlane
open scoped Classical WeierstrassCurve Topology UpperHalfPlane

variable {W : WeierstrassCurve ℂ}

abbrev Triple := Fin 3 → ℂ

def raw (P : W.toAffine.Point) : Triple :=
  if P = 0 then ![0,1,0] else ![P.xCoord,P.yCoord,1]

def normal (k : Fin 3) (r : Triple) : Triple := fun i => r i / r k

def normPoint (k : Fin 3) (P : W.toAffine.Point) : Triple := normal k (raw P)

def HolAt {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (f : A → W.toAffine.Point) (x : A) : Prop :=
  ∃ r : A → Triple, AnalyticAt ℂ r x ∧ ∀ᶠ y in 𝓝 x, Represents (f y) (r y)

def dlog (i : Fin 3) (f : ℂ → W.toAffine.Point) (z : ℂ) : ℂ :=
  deriv (fun y => normPoint 1 (f y - f z) i) z

def Hol (f : ℍ → W.toAffine.Point) : Prop :=
  ∀ τ : ℍ, HolAt (f ∘ ofComplex) (τ : ℂ)

def diff (i : Fin 3) (f : ℍ → W.toAffine.Point) (τ : ℍ) : ℂ :=
  dlog i (f ∘ ofComplex) (τ : ℂ)

end PrimeTwists.ModularMap
