import PrimeTwists.PrimeSeed
import PrimeTwists.RankinGenus

/-!
# From splitting in a real quadratic field to twist parameters

Splitting at two forces the field discriminant to be one modulo eight.
For a fundamental discriminant this also gives squarefreeness. At the
odd primes the splitting character is the Legendre symbol.
-/

namespace PrimeTwists.Canonical
open scoped NumberField
open TauCeti.Multiquadratic

/-- Two distinct prime ideals of the quadratic field lie over the rational prime. -/
def SplitsAt (K : Type) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 2

/-- A real quadratic field split at the specified primes, including two,
gives a positive squarefree parameter in the required local class. -/
theorem split_parameters (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hr : 0 < NumberField.discr K) (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime) (h2 : 2 ∈ T) (hs : ∀ p ∈ T, SplitsAt K p) :
    1 < (NumberField.discr K).natAbs ∧ Squarefree (NumberField.discr K).natAbs ∧
      localClass T 1 (NumberField.discr K) := by
  have hD := isFundamentalDiscr_discr hK
  have hsplit (p : ℕ) (hp : p ∈ T) :
      fundamentalDiscriminantChar (NumberField.discr K) hD p = 1 := by
    have : Fact p.Prime := ⟨ht p hp⟩
    exact (fundamentalDiscriminantChar_discr_eq_one_iff hK p).mpr (hs p hp)
  have h8 : NumberField.discr K % 8 = 1 :=
    (fundamentalDiscriminantChar_two_eq_one_iff hD).mp (by
      simpa only [Nat.cast_ofNat] using hsplit 2 h2)
  refine ⟨?_, Int.squarefree_natAbs.mpr ?_, h8, ?_⟩
  · have ha := NumberField.abs_discr_gt_two (K := K) (by omega)
    rw [abs_of_pos hr] at ha
    omega
  · rcases Int.isFundamentalDiscr_iff_squarefree.mp hD with ⟨_,h⟩ | ⟨h,_⟩
    · exact h
    · omega
  · intro p hp hprime
    have : Fact p.Prime := ⟨hprime⟩
    by_cases he : p = 2
    · subst p
      rw [legendreSym.mod, legendreSym.mod 2 1]
      congr 1
      omega
    · rw [legendreSym.at_one, ← fundamentalDiscriminantChar_natCast_eq_legendreSym hD he,
        Int.cast_natCast]
      exact hsplit p hp

#print axioms split_parameters
end PrimeTwists.Canonical
