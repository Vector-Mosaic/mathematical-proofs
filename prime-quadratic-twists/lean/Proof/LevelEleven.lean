import ClassHeight

/-!
# The level ideal for discriminant −391 at level eleven

The conductor prime splits in the quadratic field. Its level ideal has norm
eleven for either choice of the split orientation, hence genus sign −1.
-/

noncomputable section
namespace PrimeTwists.Eleven
open Canonical TauCeti
open scoped NumberField nonZeroDivisors

theorem pair : HeegnerPair 11 (-23) 17 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  · exact (Int.prime_iff_natAbs_prime.mpr (by decide : (-23 : ℤ).natAbs.Prime)).squarefree
  · exact (Int.prime_iff_natAbs_prime.mpr (by decide : (17 : ℤ).natAbs.Prime)).squarefree
  · intro q hq h
    have he := (Nat.prime_dvd_prime_iff_eq h (by decide : Nat.Prime 11)).mp
      (Nat.mem_primeFactors.mp hq).2.1
    subst q
    norm_num

theorem level_genus {B : ShortCurve} (S : Canonical.Sheet B (-23) 17)
    (hB : conductor B = 11) :
    ∃ I : S.F.A, I.val = RingHom.ker S.quotient.toRingHom ∧ Ideal.absNorm I.val = 11 ∧
      S.genus (ClassGroup.mk0 I) = -1 := by
  let J := RingHom.ker S.quotient.toRingHom
  have hn : Ideal.absNorm J = 11 := by
    let _ : NeZero (conductor B) := ⟨conductor_ne B⟩
    have e : (𝓞 S.F.K ⧸ J) ≃ₐ[ℤ] ZMod (conductor B) :=
      Ideal.quotientKerAlgEquivOfSurjective S.onto
    rw [Ideal.absNorm_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
      ZMod.card, hB]
  let I : S.F.A := ⟨J, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by omega)⟩
  have hI : Ideal.absNorm I.val = 11 := hn
  refine ⟨I, rfl, hI, Units.ext ?_⟩
  rw [S.genus_apply I (by rw [hI]; decide), hI]
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [kroneckerSym_eq_legendreSym _ 11 (by decide)]
  norm_num

#print axioms pair
#print axioms level_genus
end PrimeTwists.Eleven
