import MBasic
import MPWeights
import MPCharacter
import LMBase

/-!
# Two expansions of the moment

Absolute convergence in a common region will identify the two expansions.
The vertical boundary uses the form with the Dirichlet character on the
inside. The reflection and the initial germ use the elliptic twists.
-/
noncomputable section
namespace PrimeTwists.Moment
open TauCeti
open scoped Classical WeierstrassCurve

variable (E : ShortCurve) (M : ℕ) [NeZero M]

/-- Only squarefree twists in the support enter. -/
def active (b : ℕ) : Prop := Squarefree b ∧ weight M b ≠ 0

/-- Entire twists, normalized at one, with estimates uniform in the twist. -/
structure Completions (ε : ℤˣ) (G : ℕ → ℂ → ℂ) : Prop where
  entire : ∀ b, active M b → AnalyticOnNhd ℂ (G b) Set.univ
  reflect : ∀ b, active M b → ∀ z, G b z = ((ε : ℤ) : ℂ) * G b (-z)
  uniform : ∃ C : ℝ, 0 < C ∧ ∀ b, active M b → ∀ z : ℂ, |z.re| ≤ 12 →
    ‖G b z‖ ≤ C * (b : ℝ)^40
  agree : ∀ b, active M b → ∀ z : ℂ, 10 < z.re →
    G b z = (b:ℂ)^z * arch E z *
      ∑' n : ℕ, coeffE E n * (kroneckerSym (b:ℤ) n : ℂ) * (n:ℂ)^(-(1+z))

def firstSummand (G : ℕ → ℂ → ℂ) (z t : ℂ) (b : ℕ) : ℂ :=
  if active M b then
    weight M b * (b:ℂ)^(-(1+t)) * G b z * symProduct E M b z t else 0

def firstFactor (z t : ℂ) : ℂ :=
  Complex.exp (z^2) * omitEuler E M z * omitEuler E M (-z) *
    zetaAway M (2+2*t+2*z) * zetaAway M (2+2*t-2*z)

def firstSide (G : ℕ → ℂ → ℂ) (z t : ℂ) : ℂ :=
  (t^2 - z^2) * firstFactor E M z t * ∑' b, firstSummand E M G z t b

/-- No constant term at n = 0. -/
def rawTerm (z t : ℂ) (d n : ℕ) : ℂ :=
  if n.Coprime M ∧ n ≠ 0 then
    weight M d * (d:ℂ)^(-(1+t-z)) * (modified E t n *
      (jacobiSym (d:ℤ) n : ℂ) * (n:ℂ)^(-(1+z))) else 0

def rawSeries (z t : ℂ) : ℂ := ∑' d, ∑' n, rawTerm E M z t d n

/-- The factors outside the regularized n sum. -/
def secondFactor (z t : ℂ) : ℂ :=
  (t+z) * Complex.exp (z^2) * arch E z * omitEuler E M (-z) *
    zetaAway M (2+2*t+2*z)

def raw (z t : ℂ) : ℂ := secondFactor E M z t * ((1+t-z)-1) * rawSeries E M z t

/-- The vertical range for the continuation in t. -/
def windowT : Set ℂ := {t : ℂ | -(1/8) < t.re ∧ ‖t‖ < 201}
def nearT (z : ℂ) : Set ℂ := {t : ℂ | t ∈ windowT ∧ -2 < (1+t-z).re}
def farT (z : ℂ) : Set ℂ := {t : ℂ | t ∈ windowT ∧ (1+t-z).re < -3/2}

end PrimeTwists.Moment
