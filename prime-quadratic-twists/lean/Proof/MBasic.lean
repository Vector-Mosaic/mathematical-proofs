import MABounds
import PrimeTwists

/-!
# The two Dirichlet variables and modified elliptic coefficients

Here w = 1+t−z, so the second variable is t away from its pole on
the diagonal t=z. Restrict D to local squares. Summing D=d r² at
a fixed squarefree kernel d pairs z with −z. The small correction
below ensures exact symmetry of the Euler factors after this summation.
-/
noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

/-- The Fourier coefficients of the actual elliptic curve. -/
def coeffE (E : ShortCurve) (n : ℕ) : ℂ := (E.model.LFunction n : ℂ)

/-- Local correction. For Re t ≥ −1/8 its size is O(p^(−7/4)). -/
def adjust (p : ℕ) (t : ℂ) : ℂ :=
  (1 + (p:ℂ) ^ (2 + 2*t))⁻¹

def localTerm (E : ShortCurve) (p : ℕ) (t : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => coeffE E (p^(k+1)) - adjust p t * coeffE E p * coeffE E (p^k)

def modified (E : ShortCurve) (t : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, localTerm E p t (n.factorization p)

/-- Euler denominator, including primes of bad reduction. -/
def denom (E : ShortCurve) (p : ℕ) (X : ℂ) : ℂ :=
  1 - coeffE E p * X + (if p ∣ conductor E then 0 else (p:ℂ)) * X^2

def omitEuler (E : ShortCurve) (M : ℕ) (z : ℂ) : ℂ :=
  ∏ p ∈ M.primeFactors, denom E p ((p:ℂ) ^ (-(1+z)))

/-- Completed archimedean factor, normalized to one at zero. -/
def arch (E : ShortCurve) (z : ℂ) : ℂ :=
  ((Real.sqrt (conductor E) / (2 * Real.pi) : ℝ) : ℂ)^z * Complex.Gamma (1+z)

/-- ζ stripped of its local factors at the primes of M. -/
def zetaAway (M : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, if n.Coprime M ∧ n ≠ 0 then (n:ℂ) ^ (-s) else 0

/-- The correction left in the sum over squarefree kernels. -/
def symFactor (E : ShortCurve) (d p : ℕ) (z t : ℂ) : ℂ :=
  1 + (p:ℂ)^(-(3+2*t)) - adjust p t * (coeffE E p / p) *
    (jacobiSym (d:ℤ) p : ℂ) * ((p:ℂ)^z + (p:ℂ)^(-z))

def symProduct (E : ShortCurve) (M d : ℕ) (z t : ℂ) : ℂ :=
  ∏' p : Nat.Primes, if p.val ∣ M*d then 1 else symFactor E d p.val z t

def totFactor (M : ℕ) : ℂ := ∏ p ∈ M.primeFactors, (1 - 1/(p:ℂ))

def diagonalSum (E : ShortCurve) (M : ℕ) (t : ℂ) : ℂ :=
  ∑' r : ℕ, if r.Coprime M ∧ r ≠ 0 then
    modified E t (r^2) * (r:ℂ)^(-(2+2*t)) * totFactor (M*r) else 0

def diagonal (E : ShortCurve) (M : ℕ) (t : ℂ) : ℂ :=
  2*t * Complex.exp (t^2) * arch E t * omitEuler E M (-t) *
    zetaAway M (2+4*t) * diagonalSum E M t

end PrimeTwists.Moment
