import PrimeTwists.DegreeWindow
import PrimeTwists.LevelCoordinate
import QuadraticDomain

/-!
# Constructing a CM field and split level from a discriminant factorization

This step uses no statement about points on the modular curve.
-/

noncomputable section
namespace PrimeTwists.Canonical
open scoped Classical NumberField
open Level

variable {n : ℕ} {D d : ℤ}

theorem pair_field (h : HeegnerPair n D d) :
    ∃ F : Domain, NumberField.discr F.K = D*d := by
  apply exists_domain
  · rw [← Int.squarefree_natAbs, Int.natAbs_mul]
    exact (Nat.squarefree_mul h.cop).mpr
      ⟨Int.squarefree_natAbs.mpr h.fixed, Int.squarefree_natAbs.mpr h.varying⟩
  · exact lt_trans h.imag (by decide)
  · simpa only [mul_one] using h.modD.mul h.modd

/-- Choose one root at each exact prime power, including powers of two. -/
theorem level_exists (h : HeegnerPair n D d) :
    ∃ l : Values n, Satisfies n ((1 - D*d) / 4) l := by
  let c := (1 - D*d) / 4
  have he : 1 - 4*c = D*d := by
    have h1 : D*d ≡ 1 [ZMOD 8] := h.split.1
    unfold c Int.ModEq at *
    omega
  have h8 : 1 - 4*c ≡ 1 [ZMOD 8] := he.symm ▸ h.split.1
  have hv : ∀ i : Slot n, ∃ a : ZMod (modulus n i), a ^ 2 - a + c = 0 := by
    intro i
    have hs : @legendreSym (q n i) ⟨prime n i⟩ (1 - 4*c) = 1 := by
      rw [he]
      exact (h.split.2 _ (primes n i).property (prime n i)).trans
        (@legendreSym.at_one (q n i) ⟨prime n i⟩)
    obtain ⟨z, hz⟩ := (LevelCoordinate.factor (prime n i) (e n i) c h8 hs).choices
    obtain ⟨a, ha, _⟩ := (LevelCoordinate.factor_allowed (prime n i) (e n i) c h8 hs z).mp
      ((hz z).mpr (.inl rfl))
    refine ⟨a, ?_⟩
    have h0 : (Orientations.generatorPolynomial c a : ZMod (modulus n i)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, modulus, Nat.cast_pow]
      exact ha
    simpa only [Orientations.generatorPolynomial, Int.cast_add, Int.cast_sub, Int.cast_pow] using h0
  choose l hl using hv
  exact ⟨l, hl⟩

#print axioms pair_field
#print axioms level_exists
end PrimeTwists.Canonical
