import OrbitBasic

/-! # Coefficients and normalized transformation of a binary quartic -/

noncomputable section
namespace TwoMarked.QuarticGap

@[ext] structure Q (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K

section
variable {K : Type} [CommRing K]

def eval (f : Q K) (x y : K) : K :=
  f.a*x^4 + f.b*x^3*y + f.c*x^2*y^2 + f.d*x*y^3 + f.e*y^4

/-- Normalized row action with determinant weight minus two. -/
def Transforms (m : Orbit.Small K) (f g : Q K) : Prop :=
  ∀ x y, eval f (m 0 0*x + m 1 0*y) (m 0 1*x + m 1 1*y) = m.det^2*eval g x y

/-- Ordinary quartic discriminant over the integers, in particular also at 2 and 3. -/
def disc (f : Q K) : K :=
  256*f.a^3*f.e^3 - 192*f.a^2*f.b*f.d*f.e^2 - 128*f.a^2*f.c^2*f.e^2
  + 144*f.a^2*f.c*f.d^2*f.e - 27*f.a^2*f.d^4 + 144*f.a*f.b^2*f.c*f.e^2
  - 6*f.a*f.b^2*f.d^2*f.e - 80*f.a*f.b*f.c^2*f.d*f.e + 18*f.a*f.b*f.c*f.d^3
  + 16*f.a*f.c^4*f.e - 4*f.a*f.c^3*f.d^2 - 27*f.b^4*f.e^2
  + 18*f.b^3*f.c*f.d*f.e - 4*f.b^3*f.d^3 - 4*f.b^2*f.c^3*f.e + f.b^2*f.c^2*f.d^2

end

variable {p : ℕ} [Fact p.Prime]

def Integral (f : Q ℚ_[p]) : Prop :=
  ‖f.a‖ ≤ 1 ∧ ‖f.b‖ ≤ 1 ∧ ‖f.c‖ ≤ 1 ∧ ‖f.d‖ ≤ 1 ∧ ‖f.e‖ ≤ 1

end TwoMarked.QuarticGap
