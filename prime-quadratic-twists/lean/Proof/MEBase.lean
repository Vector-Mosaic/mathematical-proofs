import MSetup
import MACoeff

/-!
# Local factors at a fixed squarefree twist

All symbols below use positive numerator d. For p outside M the Kronecker
symbol is the usual Jacobi symbol. The denominator includes bad primes
so we can later remove all primes of M from the elliptic series.
-/
noncomputable section
namespace PrimeTwists.Moment
open TauCeti
open scoped Classical

variable (E : ShortCurve) (M b : ℕ)

def nSum (r : ℕ) (z t : ℂ) : ℂ :=
  ∑' n : ℕ, if n.Coprime M ∧ n ≠ 0 then modified E t n *
    (jacobiSym ((b*r^2:ℕ):ℤ) n : ℂ) * (n:ℂ)^(-(1+z)) else 0

def twistSeries (z : ℂ) : ℂ :=
  ∑' n : ℕ, coeffE E n * (kroneckerSym (b:ℤ) n : ℂ) * (n:ℂ)^(-(1+z))

def localX (b p : ℕ) (z : ℂ) : ℂ :=
  (jacobiSym (b:ℤ) p : ℂ) * (p:ℂ)^(-(1+z))

def numerator (p : ℕ) (z t : ℂ) : ℂ :=
  1 - adjust p t * coeffE E p * localX b p z

def twistDenom (p : ℕ) (z : ℂ) : ℂ :=
  denom E p (localX b p z)

end PrimeTwists.Moment
