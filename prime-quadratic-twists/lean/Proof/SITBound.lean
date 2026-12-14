import Mathlib

/-!
A nonintegral root can be removed from a polynomial with integral coefficients
if its value is absorbed into the new leading coefficient. Iterating this step
bounds the product over any finite set of distinct nonintegral roots.
-/

namespace PrimeTwists.ShaProof

open Polynomial

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

/-- Synthetic division, with the quotient scaled by the root. -/
private theorem scaled_coeff_le {x : K} (hx : 1 < v x) (Q : K[X])
    (hi : ∀ n, v (((X - C x) * Q).coeff n) ≤ 1) :
    ∀ n, v ((C x * Q).coeff n) ≤ 1 := by
  intro n
  rw [coeff_C_mul]
  induction n with
  | zero =>
    have h := hi 0
    rwa [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, v.map_neg] at h
  | succ n ih =>
    have h := hi (n+1)
    rw [coeff_X_sub_C_mul] at h
    have hn : v (Q.coeff n) ≤ 1 := by
      rw [map_mul] at ih
      exact (le_mul_of_one_le_left' hx.le).trans ih
    simpa only [sub_sub_cancel] using v.map_sub_le hn h

theorem leading_mul_prod_roots_le (P : K[X]) (hi : ∀ n, v (P.coeff n) ≤ 1)
    (s : Finset K) (hr : ∀ x ∈ s, P.IsRoot x) (hv : ∀ x ∈ s, 1 < v x) :
    v (P.leadingCoeff * ∏ x ∈ s, x) ≤ 1 := by
  classical
  induction s using Finset.induction_on generalizing P with
  | empty => simpa only [Finset.prod_empty, mul_one, leadingCoeff] using hi P.natDegree
  | @insert x s hx ih =>
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr (hr x (Finset.mem_insert_self x s))
    have hQ (a : K) (ha : a ∈ s) : (C x * Q).IsRoot a := by
      have h := hr a (Finset.mem_insert_of_mem ha)
      rw [IsRoot, eval_mul, eval_sub, eval_X, eval_C] at h
      have hax : a ≠ x := by rintro rfl; exact hx ha
      rw [IsRoot, eval_mul, (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hax), mul_zero]
    have h := ih (C x * Q) (scaled_coeff_le v (hv x (Finset.mem_insert_self x s)) Q hi)
      hQ (fun y hy => hv y (Finset.mem_insert_of_mem hy))
    rw [leadingCoeff_mul, leadingCoeff_C] at h
    rw [leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul, Finset.prod_insert hx,
      ← mul_assoc, mul_comm Q.leadingCoeff x]
    exact h

end PrimeTwists.ShaProof
