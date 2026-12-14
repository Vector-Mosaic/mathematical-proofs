import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.Localization.Ideal

/-!
# Polynomial vanishing away from finitely many characteristics

Apply the Nullstellensatz over the rationals with complex points. Clearing the
single denominator from membership in the localized ideal yields a uniform
exceptional integer for all target fields.
-/

namespace PrimeTwists.Elliptic.Specialize
open MvPolynomial
open scoped nonZeroDivisors

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem spread {ι : Type} [Fintype ι] (S : Set (MvPolynomial ι ℤ)) (d : MvPolynomial ι ℤ)
    (h : ∀ z : ι → ℂ, (∀ f ∈ S, eval₂ (Int.castRingHom ℂ) z f = 0) →
      eval₂ (Int.castRingHom ℂ) z d = 0) :
    ∃ b : ℕ, b ≠ 0 ∧ ∀ (K : Type) [Field K], (b : K) ≠ 0 → ∀ z : ι → K,
      (∀ f ∈ S, eval₂ (Int.castRingHom K) z f = 0) → eval₂ (Int.castRingHom K) z d = 0 := by
  let ρ := algebraMap (MvPolynomial ι ℤ) (MvPolynomial ι ℚ)
  have eval_ρ (z : ι → ℂ) (f : MvPolynomial ι ℤ) :
      aeval z (ρ f) = eval₂ (Int.castRingHom ℂ) z f := by
    dsimp only [ρ]
    rw [MvPolynomial.algebraMap_def, aeval_def, eval₂_map, Subsingleton.elim
      ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℂ)]
  have hr : ρ d ∈ ((Ideal.span S).map ρ).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro z hz
    rw [eval_ρ]
    exact h z fun f hf => (eval_ρ z f).symm.trans
      (hz (ρ f) (Ideal.mem_map_of_mem ρ (Ideal.subset_span hf)))
  obtain ⟨n, hn⟩ := hr
  rw [← map_pow] at hn
  obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (ℤ⁰.map (C (σ := ι))) (MvPolynomial ι ℚ) (Ideal.span S) (d ^ n)).mp hn
  refine ⟨a.natAbs, Int.natAbs_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha), ?_⟩
  intro K _ hb z hz
  let e := eval₂Hom (Int.castRingHom K) z
  have he : Ideal.span S ≤ RingHom.ker e :=
    Ideal.span_le.mpr fun f hf => RingHom.mem_ker.mpr (hz f hf)
  have hzero := RingHom.mem_ker.mp (he hm)
  rw [map_mul, map_pow] at hzero
  have ha' : e (C a) ≠ 0 := by
    change (eval₂ (Int.castRingHom K) z (C a)) ≠ 0
    rw [eval₂_C, Int.coe_castRingHom]
    intro ha₀
    apply hb
    rcases Int.natAbs_eq a with ha₁ | ha₁ <;> rw [ha₁] at ha₀ <;> simpa using ha₀
  exact of_not_not fun hd => (mul_ne_zero ha' (pow_ne_zero n hd)) hzero

#print axioms spread
end PrimeTwists.Elliptic.Specialize
