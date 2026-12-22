import NodalLift
import GlueInvariant

/-! # Nodal multiplicity of an integral orbit

This transfers the local count to the arithmetic multiplicity used by
the sieve. A fixed discriminant normalization does not change the answer
at primes away from its factors. -/

noncomputable section
namespace TwoMarked.NodalLift
open Orbit Glue QuarticGap SingularFlags

variable (p : ℕ) [Fact p.Prime]

def completion (A : Mat ℤ) : Mat ℤ_[p] := (Int.castRingHom ℤ_[p]).mapMatrix A

theorem completion_reduce (A : Mat ℤ) :
    PadicInt.toZMod.mapMatrix (completion p A) = (Int.castRingHom (ZMod p)).mapMatrix A := by
  ext i j
  simp [completion]

theorem completion_eq (A : Mat ℤ) :
    asPadic (completion p A) = (Int.castRingHom ℚ_[p]).mapMatrix A := by
  ext i j
  simp [completion,asPadic]

theorem completion_disc (A : Mat ℤ) :
    disc (quarticOf (asPadic (completion p A)) 0) = (D A : ℚ_[p]) := by
  rw [completion_eq, ← map_quarticOf, ← map_disc]
  rfl

theorem orbitMult_eq_count (A : Mat ℤ) :
    orbitMult (integralOrbit A) p = (choices (asPadic (completion p A))).ncard := by
  let q : Nat.Primes := ⟨p, Fact.out⟩
  rw [orbitMult_mk]
  change mult (rationalize A) q.val = _
  rw [mult_prime, At, int_atPlace, Nat.card_coe_set_eq, completion_eq]

theorem of_count (A : Mat ℤ)
    (h : (choices (asPadic (completion p A))).ncard =
      (disc (quarticOf (asPadic (completion p A)) 0)).valuation.toNat / 2 + 1) :
    orbitMult (integralOrbit A) p = 1 + (D A).natAbs.factorization p / 2 := by
  rw [orbitMult_eq_count, h, completion_disc, Padic.valuation_intCast, Int.toNat_natCast,
    Nat.factorization_def _ (Fact.out : p.Prime), Nat.add_comm]
  rfl

theorem orbitMult_nodal (A : Mat ℤ) (g : Fin 4 → Orbit.Small (ZMod p)) (hg : ∀ i, (g i).det = 1)
    (hc : SingularFlags.Centered (transform g ((Int.castRingHom (ZMod p)).mapMatrix A)))
    (hp : Pairs (transform g ((Int.castRingHom (ZMod p)).mapMatrix A)))
    (hh : (hessian (transform g ((Int.castRingHom (ZMod p)).mapMatrix A))).det ≠ 0)
    (ht : tangent (transform g ((Int.castRingHom (ZMod p)).mapMatrix A)) (Matrix.single 0 0 1) ≠ 0)
    (hn : D A ≠ 0) :
    orbitMult (integralOrbit A) p = 1 + (D A).natAbs.factorization p / 2 := by
  rw [← completion_reduce p A] at hc hp hh ht
  apply of_count
  exact nodal_ncard (completion p A) g hg hc hp hh ht
    (by rw [completion_disc]; exact Int.cast_ne_zero.mpr hn)

omit [Fact p.Prime] in
/-- Remove any prime-to-p cofactor in the discriminant identity. -/
theorem strip_cofactor (A : Mat ℤ) {c d : ℤ} (he : D A = c*d)
    (hn : D A ≠ 0) (hc : ¬ p ∣ c.natAbs)
    (h : orbitMult (integralOrbit A) p = 1 + (D A).natAbs.factorization p / 2) :
    orbitMult (integralOrbit A) p = 1 + d.natAbs.factorization p / 2 := by
  rw [he] at hn
  have hc' := Int.natAbs_ne_zero.mpr (left_ne_zero_of_mul hn)
  have hd' := Int.natAbs_ne_zero.mpr (right_ne_zero_of_mul hn)
  rw [h, he, Int.natAbs_mul, Nat.factorization_mul hc' hd', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hc, zero_add]


/-- On the scaled label the quartic discriminant is 256 M¹² times the
elliptic discriminant. The extra factors are invisible away from 2M. -/
theorem strip_scale (A : Mat ℤ) {M d : ℤ} (he : D A = 256*M^12*d)
    (hn : D A ≠ 0) (h₂ : p ≠ 2) (hM : ¬ p ∣ M.natAbs)
    (h : orbitMult (integralOrbit A) p = 1 + (D A).natAbs.factorization p / 2) :
    orbitMult (integralOrbit A) p = 1 + d.natAbs.factorization p / 2 := by
  apply strip_cofactor p A he hn _ h
  have hp : p.Prime := Fact.out
  rw [Int.natAbs_mul, Int.natAbs_pow, show (256 : ℤ).natAbs = 2^8 by decide]
  intro bad
  rcases hp.dvd_mul.mp bad with h₁ | h₁₂
  · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h₁))
  · exact hM (hp.dvd_of_dvd_pow h₁₂)

end TwoMarked.NodalLift
