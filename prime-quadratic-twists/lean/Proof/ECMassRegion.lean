import ECMassForm

/-!
# The real ellipsoid for the polar form
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open TauCeti Isogeny
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] {p : ℕ}
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
open Matrix

def region {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Set (Fin d → ℝ) :=
  {x | x ⬝ᵥ (realGram A *ᵥ x) ≤ 2}

end PrimeTwists.Elliptic.Mass
