import MSecond
import LMGamma

/-! The reflection factors that depend periodically on the squarefree index. -/
noncomputable section
namespace PrimeTwists.Moment

variable {M : ℕ} [NeZero M]

def phase (ψ : DirichletCharacter ℂ M) [NeZero ψ.conductor] (k : ℕ) [NeZero k]
    (r l : ℕ) (w : ℂ) : ℂ :=
  let ξ := primitiveTwist ψ k
  K ξ.Even w * ξ.rootNumber * ξ⁻¹ l * trim ξ (M*r) w

end PrimeTwists.Moment
