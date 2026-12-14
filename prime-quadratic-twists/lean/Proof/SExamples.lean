import XSeed
import XFive
import SFClasses

/-!
# Finite Tate–Shafarevich groups on the two explicit pairs of prime classes

The seeds of discriminants −39 and −15 determine the two ranks.
The local data of the varying factor give the congruences and,
at conductor 11, the quadratic residue conditions.
-/

noncomputable section
namespace PrimeTwists
open Varying Canonical ComplexAdic Elliptic.Specialize ShaProof
open scoped Classical WeierstrassCurve

namespace Marked11

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The twist by 13 has positive rank, fixing the order of the two classes. -/
theorem classes_finite (hnf : NewformInput embedding) :
    (ChebotarevClass fun p => p % 8 = 5 ∧ legendreSym 11 p = -1 ∧
      ∃ hp : p.Prime, (E.primeTwist p hp).rank = 1 ∧ Finite (E.primeTwist p hp).model.sha) ∧
    (ChebotarevClass fun p => p % 8 = 3 ∧ legendreSym 11 p = 1 ∧
      ∃ hp : p.Prime, (E.negPrimeTwist p hp).rank = 0 ∧ Finite (E.negPrimeTwist p hp).model.sha) := by
  obtain ⟨S, hy⟩ := seed
  have hN : (conductor E).primeFactors ⊆ Nat.primeFactors 88 := by
    rw [conductor_eq]
    exact Nat.primeFactors_mono (by decide) (by decide)
  obtain ⟨he, h₁, h₀⟩ := class_ranks_finite hnf parameter S (by decide) hy
    (by norm_num) (by norm_num) (by decide) (by decide) hN (by decide)
    (by decide) (by decide) hN (by decide)
  obtain ⟨ha, hb⟩ := (alternatives he).resolve_right (by
    rintro ⟨_, h⟩
    exact rank13.ne' (by simpa using h))
  rw [hb] at h₁
  rw [ha] at h₀
  have h11 : Nat.Prime 11 := by decide
  have h11' : 11 ∈ Nat.primeFactors 88 := Nat.mem_primeFactors.mpr ⟨h11, by decide, by decide⟩
  constructor
  · apply h₁.mono
    rintro p _ ⟨_, ⟨hp, hl⟩, q, hr⟩
    have hv := hl 11 h11' h11
    refine ⟨?_, ?_, q, hr⟩
    · have := hp.eq
      norm_num at this
      omega
    · norm_num at hv
      exact hv
  · apply h₀.mono
    rintro p _ ⟨_, ⟨hp, hl⟩, q, hr⟩
    have hv := hl 11 h11' h11
    refine ⟨?_, ?_, q, hr⟩
    · have := hp.eq
      norm_num at this
      omega
    · norm_num at hv
      exact hv

#print axioms classes_finite
end Marked11

namespace Congruent

private theorem finite_of_eq {B C : ShortCurve} (h : B = C) (hf : Finite B.model.sha) :
    Finite C.model.sha := by
  subst C
  exact hf

/-- At level 32 the positive and negative twists are equal. The rank-zero
calculation at 3 distinguishes the two classes from the seed of discriminant −15. -/
theorem classes_finite (hnf : NewformInput embedding) :
    (ChebotarevClass fun p => p % 8 = 5 ∧ ∃ hp : p.Prime,
      (E.primeTwist p hp).rank = 1 ∧ (E.negPrimeTwist p hp).rank = 1 ∧
      Finite (E.primeTwist p hp).model.sha ∧ Finite (E.negPrimeTwist p hp).model.sha) ∧
    (ChebotarevClass fun p => p % 8 = 3 ∧ ∃ hp : p.Prime,
      (E.primeTwist p hp).rank = 0 ∧ (E.negPrimeTwist p hp).rank = 0 ∧
      Finite (E.primeTwist p hp).model.sha ∧ Finite (E.negPrimeTwist p hp).model.sha) := by
  obtain ⟨S⟩ := exists_sheet initial
  have hn : (conductor E).primeFactors ⊆ Nat.primeFactors 8 := by
    rw [conductor_eq]
    decide +kernel
  obtain ⟨he, h₁, h₀⟩ := class_ranks_finite hnf parametrization S (by decide) (sheet_infinite S)
    (by norm_num) (by norm_num) (by decide) (by decide) hn (by decide)
    (by decide) (by decide) hn (by decide)
  have hc : (E.twist ((-3 : ℤ) : ℚ) (by norm_num)).rank = 0 := by
    simpa [ShortCurve.negPrimeTwist] using neg_rank_zero_three (by decide : Nat.Prime 3) rfl
  rw [hc, zero_add] at he
  rw [he] at h₁
  rw [hc] at h₀
  constructor
  · apply h₁.mono
    rintro p hp ⟨_, hl, _, hr⟩
    have h8 : p % 8 = 5 := by
      have := hl.1.eq
      omega
    have h : (E.primeTwist p hp).rank = 1 ∧ Finite (E.primeTwist p hp).model.sha := hr
    exact ⟨h8, hp, h.1, by rw [twist_sign, h.1], h.2, finite_of_eq (twist_sign p hp).symm h.2⟩
  · apply h₀.mono
    rintro p hp ⟨_, hl, _, hr⟩
    have h8 : p % 8 = 3 := by
      have := hl.1.eq
      norm_num at this
      omega
    have h : (E.negPrimeTwist p hp).rank = 0 ∧ Finite (E.negPrimeTwist p hp).model.sha := hr
    exact ⟨h8, hp, by rw [← twist_sign, h.1], h.1, finite_of_eq (twist_sign p hp) h.2, h.2⟩

#print axioms classes_finite
end Congruent
end PrimeTwists
