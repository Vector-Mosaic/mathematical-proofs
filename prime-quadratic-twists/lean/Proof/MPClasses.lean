import Mathlib
import PrimeTwists.Enlarge

/-! Arithmetic progressions and the square class of the squarefree kernel. -/

noncomputable section

namespace PrimeTwists.Moment

variable {M d g r : ℕ}

/-- Removing a square from the progression of one preserves all the prescribed local signs. -/
theorem progression_class [NeZero M] (h8 : 8 ∣ M) (hd : d ≡ 1 [MOD M]) (he : d = g * r^2) :
    localClass M.primeFactors 1 g ∧ g.Coprime M ∧ 0 < g ∧ g ≡ 1 [MOD 8] := by
  subst d
  have hu : (g * r^2).Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd, Nat.cast_one]
    exact isUnit_one
  obtain ⟨hg,hr⟩ := Nat.coprime_mul_iff_left.mp hu
  have hr' := hr.of_dvd_left (dvd_pow_self r two_ne_zero)
  have hsig := (residueSig_eq_iff_nat (Nat.coprime_one_left M) hg).mpr ⟨r,hr',hd.symm⟩
  have hlocal : localClass M.primeFactors 1 g := by
    simpa only [Nat.cast_one] using residueSig_localClass h8 hg (Nat.coprime_one_left M) hsig.symm
  have hmod : g ≡ 1 [MOD 8] := Int.natCast_modEq_iff.mp (by simpa using hlocal.1)
  have hp : 0 < g := Nat.pos_of_ne_zero fun he => by
    rw [he] at hmod
    exact (by decide : ¬ (0:ℕ) ≡ 1 [MOD 8]) hmod
  exact ⟨hlocal,hg,hp,hmod⟩

/-- Character orthogonality projects onto the progression of one, including nonunits. -/
theorem progression_indicator (M : ℕ) [NeZero M] (d : ℕ) :
    (if d ≡ 1 [MOD M] then (1:ℂ) else 0) =
      (∑ ψ : DirichletCharacter ℂ M, ψ d) / M.totient := by
  have he : (d : ZMod M) = 1 ↔ d ≡ 1 [MOD M] := by
    simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff d 1 M
  rw [DirichletCharacter.sum_characters_eq ℂ, if_congr he rfl rfl]
  split
  · exact (div_self (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos M)).ne')).symm
  · rw [zero_div]

end PrimeTwists.Moment
