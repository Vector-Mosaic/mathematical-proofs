import PrimeTwists.Cyclotomic
import PrimeTwists.ScalarAverage
import PrimeTwists.Silverman
import PrimeTwists.Tate

/-!
# The prime congruence from the determinant

Equality on the full two-power torsion gives equality of the reduced Tate
matrices. The Weil pairing identifies the determinant with the cyclotomic
character, whose values at arithmetic Frobenius and complex conjugation
give the two sides of the congruence.
-/

namespace PrimeTwists.Descent

open Tate Kummer
open scoped Classical

/-- Equality of two Galois actions on all torsion at level j is detected
by reducing the integral Tate matrices at the same level. -/
theorem torsion_matrix (W : WeierstrassCurve ℚ) [W.IsElliptic] (j : ℕ) (σ τ : GQ)
    (he : ∀ X : Points W, (2 ^ j : ℕ) • X = 0 → act W σ X = act W τ X) :
    redMat j (ρ W σ) = redMat j (ρ W τ) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  apply tors_faithful W j
  rw [← tors_equivariant, ← tors_equivariant]
  exact he _ ((tors_kernel W j _).mpr ⟨_, rfl⟩)

/-- Frobenius acting as a conjugate of complex conjugation on E[2^j]
forces the rational prime to be congruent to −1 modulo 2^j. -/
theorem frob_congruence (E : ShortCurve) (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : GQ) (j : ℕ)
    (he : ∀ X : Points E.model, (2 ^ j : ℕ) • X = 0 →
      act E.model (frob p) X = act E.model (h * conjugation embedding * h⁻¹) X) :
    2 ^ j ∣ p + 1 := by
  have hf : (ρ E.model (frob p)).det = p := by
    rw [det_ρ]
    exact cyclotomicTwo_frob p hp ((Nat.coprime_primes hp Nat.prime_two).mpr hp₂)
  have hc : (ρ E.model (h * conjugation embedding * h⁻¹)).det = -1 := by
    rw [ScalarAverage.det_conj]
    exact determinant E.model 0 embedding
  have hd : PadicInt.toZModPow j (ρ E.model (frob p)).det =
      PadicInt.toZModPow j (ρ E.model (h * conjugation embedding * h⁻¹)).det := by
    rw [RingHom.map_det, RingHom.map_det]
    exact congrArg Matrix.det (torsion_matrix E.model j _ _ he)
  rw [hf, hc, map_natCast, map_neg, map_one] at hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_one, hd, neg_add_cancel]

#print axioms torsion_matrix
#print axioms frob_congruence

end PrimeTwists.Descent
