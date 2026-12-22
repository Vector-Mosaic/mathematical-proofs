import TransferenceFlags
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Quantitative radii in the dyadic singular-flag estimate -/

namespace TwoMarked.Flags

open Finset TwoMarked.Transference
open scoped Classical

/-- Arithmetic for the particular exponents in the sieve. -/
theorem scale_bounds {T δ σ η r : ℝ} (hT : 1 ≤ T) (hd : 0 < δ) (hδ : δ ≤ 1/10)
    (hσ : σ = δ/8) (hη : η = δ/4) (hr : r = T^(1/3+σ)) :
    1 ≤ T^η ∧ T^η ≤ T ∧ 1 ≤ r ∧ T*r^σ ≤ r^3 ∧ T^η*r ≤ T^(1/3+δ) := by
  have ht : 0 < T := by linarith
  subst r
  refine ⟨Real.one_le_rpow hT (by linarith), ?_, Real.one_le_rpow hT (by linarith), ?_, ?_⟩
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT (show η ≤ (1 : ℝ) by linarith)
  · rw [← Real.rpow_mul ht.le, ← Real.rpow_mul_natCast ht.le]
    conv_lhs => lhs; rw [← Real.rpow_one T]
    rw [← Real.rpow_add ht]
    apply Real.rpow_le_rpow_of_exponent_le hT
    norm_num
    nlinarith [show 0 ≤ σ by linarith, show σ ≤ 1 by linarith]
  · rw [← Real.rpow_add ht]
    apply Real.rpow_le_rpow_of_exponent_le hT
    linarith

theorem N_mono {d : ℕ} (B : AddSubgroup (Vec d)) {s t : ℝ} (hst : s ≤ t) :
    N B s ≤ N B t := by
  apply card_le_card
  intro v hv
  obtain ⟨hh,hl⟩ := mem_points.mp hv
  refine mem_points.mpr ⟨mem_cube.mpr ?_, hl⟩
  intro i
  have hx := mem_cube.mp hh i
  have h := Nat.floor_mono hst
  omega

/-- The saving in the singular-flag proposition for all T ≥ 1. We apply
the packing bound at radius 2U so that no small dyad exception is needed.
The sole counting hypothesis is hI on the ordinary singular lattice. -/
theorem dyadic_power (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p))
    {T U r I δ σ η : ℝ} (hP : ∀ p ∈ P, T ≤ p ∧ (p : ℝ) < 2 * T)
    (hT : 1 ≤ T) (hd : 0 < δ) (hδ : δ ≤ 1/10)
    (hσ : σ = δ/8) (hη : η = δ/4) (hr : r = T^(1/3+σ)) (hU : T^(1/3+δ) ≤ U)
    (hI : (∑ p ∈ P, ∑ x ∈ X p, (N (A x) r : ℝ)) ≤ I * r^16) :
    (∑ p ∈ P, ∑ x ∈ X p, (N (L x) U : ℝ)) ≤
      2 * (14 : ℝ)^16 * (32 + I) * U^16 * T^(-η) := by
  have ht : 0 < T := by linarith
  obtain ⟨hM,hm,hr',_,hu⟩ := scale_bounds hT hd hδ hσ hη hr
  have h2 : 2 * T^η * r ≤ 2 * U := by linarith
  have h' := dyadic_flags P X hP hM hm hr' h2 hI
  have hU' : 0 ≤ U := by nlinarith [hu.trans hU]
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ T^η * (∑ p ∈ P, ∑ x ∈ X p, (N (L x) (2*U) : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)
      intro p _
      exact sum_le_sum (fun x _ => Nat.cast_le.mpr (N_mono _ (by linarith)))
    _ ≤ _ := h'.trans_eq (by ring)

end TwoMarked.Flags

#print axioms TwoMarked.Flags.dyadic_power

