module

public import PrimeTwists.RankinGenus

@[expose] public section

/-!
# Symmetry of the genus sign on ideal norms

Reflection gives symmetry of the weighted count at every prime power.
At a norm attained by an ideal, the unweighted count is positive, so
cancellation gives symmetry of the sign itself, even at ramified primes.
-/

namespace PrimeTwists.Rankin

open TauCeti
open scoped NumberField nonZeroDivisors

variable (K : Type) [Field K] [NumberField K]

/-- The two discriminant factors contribute symmetrically to every
coefficient, including coefficients at indices not attained as norms. -/
theorem genusNumber_swap (hK : Module.finrank ℚ K = 2)
    (D d : ℤ) (hΔ : NumberField.discr K = D * d) (n : ℕ) :
    genusNumber K D d n = genusNumber K d D n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [genusNumber, normSign]
  | prime_pow p k hp =>
    rw [genusNumber_prime_pow K hK D d hΔ p hp,
      genusNumber_prime_pow K hK d D (hΔ.trans (mul_comm D d)) p hp,
      ← Finset.sum_range_reflect (fun i => kroneckerSym d p ^ i * kroneckerSym D p ^ (k - i))
        (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hle, mul_comm]
  | coprime a b ha hb hc ia ib =>
    have ha' : a ≠ 0 := by omega
    have hb' : b ≠ 0 := by omega
    rw [genusNumber_mul K D d ha' hb' hc, genusNumber_mul K d D ha' hb' hc, ia, ib]

/-- The given ideal witnesses positivity of the coefficient at its norm. -/
theorem ideal_count_pos (I : (Ideal (𝓞 K))⁰) :
    0 < dedekindZetaCoeff K (Ideal.absNorm I.val) := by
  rw [← card_normFiber_eq_dedekindZetaCoeff K (Ideal.absNorm_ne_zero_of_nonZeroDivisors I)]
  exact Finset.card_pos.mpr ⟨I, (mem_normFiber K).mpr rfl⟩

/-- Interchange the two discriminant factors at the norm of any
nonzero integral ideal. No coprimality with the discriminant is needed. -/
theorem normSign_swap (hK : Module.finrank ℚ K = 2)
    (D d : ℤ) (hΔ : NumberField.discr K = D * d) (I : (Ideal (𝓞 K))⁰) :
    normSign D d (Ideal.absNorm I.val) = normSign d D (Ideal.absNorm I.val) := by
  have h : (dedekindZetaCoeff K (Ideal.absNorm I.val) : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (ideal_count_pos K I).ne'
  exact mul_right_cancel₀ h (genusNumber_swap K hK D d hΔ _)

#print axioms genusNumber_swap
#print axioms ideal_count_pos
#print axioms normSign_swap

end PrimeTwists.Rankin
