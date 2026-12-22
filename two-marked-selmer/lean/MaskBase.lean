import DescentGlobal
import MaskAction

/-! # Tests on the undilated rational orbits

The strict auxiliary prime is recorded by its natural number. Taking
q = 0 imposes no condition. There is no choice of local integral
representative built into solubility. -/

noncomputable section
open TwoMarked.Orbit TwoMarked.Glue
namespace TwoMarked.Mask

abbrev real (B : Mat ℚ) : Mat ℝ := (Rat.castHom ℝ).mapMatrix B

structure Core (q : ℕ) (x : Label) (B : Mat ℚ) : Prop where
  label : Orbit.label B = Selmer.Descent.data ℚ x
  irred : Orbit.Irreducible B
  arch : LocalLift.Soluble (real B)
  finite : ∀ p : Nat.Primes, LocalLift.Soluble (atPlace B p)
  strict : ∀ p : Nat.Primes, p.val = q → LocalLift.HasRoot (atPlace B p)

def source (q : ℕ) (x : Label) : Set RationalOrbit :=
  {c | ∃ B : Mat ℚ, rationalOrbit B = c ∧ Core q x B}

end TwoMarked.Mask
