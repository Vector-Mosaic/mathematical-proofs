import QuarticGapAlgebra

/-! # Binary quartic identities for the elementary transporter bound -/

namespace TwoMarked.QuarticGap

def CoeffBound {K : Type} [NormedField K] (f : Q K) (C : ℝ) : Prop :=
  ‖f.a‖ ≤ C ∧ ‖f.b‖ ≤ C ∧ ‖f.c‖ ≤ C ∧ ‖f.d‖ ≤ C ∧ ‖f.e‖ ≤ C

variable {K : Type} [Field K] [CharZero K]

theorem shear_terms {m : Orbit.Small K} {f g : Q K}
    (h : Transforms m f g) (hd : m.det ≠ 0) (ha : m 0 0 ≠ 0) :
    let F := shear f (m 0 1 / m 0 0)
    F.a * (m 0 0)^4 = m.det^2 * g.a ∧
    F.b * (m 0 0)^2 = m.det * (g.b - 4 * (m 1 0 / m 0 0) * g.a) := by
  have h₁ := leading (pivot_change h ha)
  have h₂ := second (div_ne_zero hd (pow_ne_zero 2 ha)) (pivot_change h ha)
  dsimp only
  rw [h₁, h₂]
  constructor <;> field_simp

end TwoMarked.QuarticGap

