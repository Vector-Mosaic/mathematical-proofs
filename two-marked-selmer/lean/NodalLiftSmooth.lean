import NodalLiftWeight
import SingularFlagsNodal

/-! # Multiplicity away from the singular locus of the discriminant

If the reduction is a smooth point of the discriminant, the local
normal form gives all the representatives. Off the discriminant
there is just one. Both cases have the same formula. -/

noncomputable section
namespace TwoMarked.NodalLift
open Orbit Glue SingularFlags

variable (p : ℕ) [Fact p.Prime]

theorem orbitMult_of_smooth (A : Mat ℤ)
    (hs : Smooth ((Int.castRingHom (ZMod p)).mapMatrix A)) (hn : D A ≠ 0) :
    orbitMult (integralOrbit A) p = 1 + (D A).natAbs.factorization p / 2 := by
  apply of_count
  rw [← completion_reduce p A] at hs
  exact SingularFlags.nodal_ncard (completion p A) hs
    (by rw [completion_disc]; exact Int.cast_ne_zero.mpr hn)

theorem delta_mod (A : Mat ℤ) :
    delta ((Int.castRingHom (ZMod p)).mapMatrix A) = 0 ↔ p ∣ (D A).natAbs := by
  rw [← map_delta]
  change ((D A : ℤ) : ZMod p) = 0 ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]

theorem orbitMult_nonexceptional (A : Mat ℤ) (hn : D A ≠ 0)
    (he : delta ((Int.castRingHom (ZMod p)).mapMatrix A) = 0 →
      Smooth ((Int.castRingHom (ZMod p)).mapMatrix A)) :
    orbitMult (integralOrbit A) p = 1 + (D A).natAbs.factorization p / 2 := by
  by_cases h : p ∣ (D A).natAbs
  · exact orbitMult_of_smooth p A (he ((delta_mod p A).mpr h)) hn
  · let q : Nat.Primes := ⟨p, Fact.out⟩
    rw [orbitMult_mk, Nat.factorization_eq_zero_of_not_dvd h]
    exact mult_unit A q h

theorem orbitMult_scaled (A : Mat ℤ) {M d : ℤ} (hd : D A = 256*M^12*d)
    (hn : D A ≠ 0) (hM : p ≠ 2 → ¬ p ∣ M.natAbs)
    (he : delta ((Int.castRingHom (ZMod p)).mapMatrix A) = 0 →
      Smooth ((Int.castRingHom (ZMod p)).mapMatrix A)) :
    orbitMult (integralOrbit A) p = 1 + d.natAbs.factorization p / 2 := by
  suffices hodd : p ≠ 2 from
    strip_scale p A hd hn hodd (hM hodd) (orbitMult_nonexceptional p A hn he)
  intro hp
  have h : p ∣ (D A).natAbs := by
    rw [hd,hp,Int.natAbs_mul,Int.natAbs_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  have h₂ := two_ne_zero (he ((delta_mod p A).mpr h))
  apply h₂
  simpa only [hp, Nat.cast_ofNat] using ZMod.natCast_self p

end TwoMarked.NodalLift

