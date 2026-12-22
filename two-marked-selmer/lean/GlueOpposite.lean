import GlueMove
import TransferenceClasses

/-! # Opposite representatives

After clearing denominators the row action on an integral tensor agrees
with the prescribed diagonal step up to p-adically integral substitutions.
The global opposite orbit can be represented by any of its integral members.
-/

noncomputable section
open TwoMarked.Orbit
namespace TwoMarked.Glue

theorem divide_sq (p : Nat.Primes) (A : Mat ℤ)
    (h : LocalLift.integral (((p.val : Local p)^2)⁻¹ •
      ((Int.castRingHom (Local p)).mapMatrix A))) :
    ∃ C : Mat ℤ, A = (p.val : ℤ)^2 • C := by
  let R := ((p.val : ℚ)^2)⁻¹ • rationalize A
  have hI (q : Nat.Primes) : LocalLift.integral (atPlace R q) := by
    have he : atPlace R q =
        ((p.val : Local q)^2)⁻¹ • (Int.castRingHom (Local q)).mapMatrix A := by
      ext i j
      change ((((p.val : ℚ)^2)⁻¹ * (A i j : ℚ) : ℚ) : Local q) =
        ((p.val : Local q)^2)⁻¹ * (A i j : Local q)
      push_cast
      rfl
    rw [he]
    by_cases hq : q = p
    · subst q
      exact h
    intro i j
    change ‖((p.val : Local q)^2)⁻¹ * (A i j : Local q)‖ ≤ 1
    rw [norm_mul,norm_inv,norm_pow,norm_other_prime q p hq, one_pow, inv_one, one_mul]
    exact Padic.norm_int_le_one _
  obtain ⟨C,hC⟩ := exists_integral R hI
  refine ⟨C, rationalize_injective ?_⟩
  have he : rationalize ((p.val:ℤ)^2 • C) = (p.val : ℚ)^2 • rationalize C := by
    ext i j
    change (((p.val : ℤ)^2 * C i j : ℤ) : ℚ) = (p.val:ℚ)^2 * (C i j : ℚ)
    push_cast
    rfl
  rw [he,hC]
  unfold R
  rw [smul_inv_smul₀ (pow_ne_zero 2
    (show (p.val:ℚ) ≠ 0 from by exact_mod_cast p.property.ne_zero))]

theorem lift_opposite (p : Nat.Primes) (B : Mat ℤ) (u : G' (Local p))
    (hu : u ∈ integral p.val) (hp : (p.val : Local p) ≠ 0)
    (h : LocalLift.integral (NodalLift.move (p.val : Local p) hp •
      (u • ((Int.castRingHom (Local p)).mapMatrix B)))) :
    ∃ C : Mat ℤ, rationalOrbit (rationalize C) = rationalOrbit (rationalize B) ∧
      ∀ A : Mat ℤ, integralOrbit A = integralOrbit C → Moving.changeAt p.val B A := by
  obtain ⟨M,hM,hI⟩ := lift_move p _ u hu hp h
  rw [← map_transform] at hI
  obtain ⟨C,hC⟩ := divide_sq p (transform M B) hI
  have hmove : Moving.changeAt p.val B C := by
    refine ⟨M,fun i => by rw [hM, abs_of_nonneg (Int.natCast_nonneg _)],?_,hC⟩
    simp only [factor,hM]
    ring
  exact ⟨C,hmove.rational p.property.ne_zero,fun _ => hmove.replace⟩

end TwoMarked.Glue

