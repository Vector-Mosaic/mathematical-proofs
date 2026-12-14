import ECMassBase
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Matrix.Order

/-!
# Coordinates for the degree form

The polar form evaluates to twice the degree on the diagonal.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] {p : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
open Matrix

variable {d : ℕ}

abbrev Ellipsoid (A : Matrix (Fin d) (Fin d) ℤ) (n : ℕ) :=
  {x : Fin d → ℤ // x ⬝ᵥ (A *ᵥ x) ≤ 2 * (n : ℤ)^2}

abbrev realGram (A : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℝ :=
  A.map (Int.castRingHom ℝ)

end PrimeTwists.Elliptic.Mass
