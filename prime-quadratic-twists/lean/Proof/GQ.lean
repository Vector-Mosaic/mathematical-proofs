import GQExpo
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

/-!
# The root number of an odd squarefree Jacobi symbol

Use the positive-exponential convention for the standard additive character.
The Jacobi theta transformation fixes the sign of its quadratic Gauss sum.
The phase is 1 or i exactly according to the parity of the Jacobi symbol.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex
open scoped Classical Real

variable {n : ℕ} [NeZero n]

private theorem std_square_sum (n : ℕ) [NeZero n] :
    ∑ x : ZMod n, ZMod.stdAddChar (x^2) =
      (1 + I) / 2 * (1 + (-I)^n) * (√n : ℝ) :=
  (square_sum_as_range n).trans (TauCeti.sum_range_cexp_two_pi_I_sq_div n)

omit [NeZero n] in
private theorem odd_phase (ho : Odd n) :
    (1 + I) / 2 * (1 + (-I)^n) = if n % 4 = 1 then 1 else I := by
  have h4 : (-I)^4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, neg_sq, I_sq, neg_one_sq]
  rw [pow_eq_pow_mod n h4]
  have hn : n % 4 = 1 ∨ n % 4 = 3 := by
    have := Nat.odd_iff.mp ho
    omega
  rcases hn with h | h
  · rw [h, ite_eq_left rfl, pow_one]
    linear_combination -(1/2 : ℂ) * I_sq
  · rw [h, ite_eq_right (by decide), show (-I)^3 = I by
      rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, neg_sq, I_sq, neg_mul_neg, one_mul]]
    linear_combination (1/2 : ℂ) * I_sq

theorem jacobiValue_neg_one (ho : Odd n) :
    jacobiValue n (-1) = if n % 4 = 1 then 1 else -1 := by
  have h : jacobiValue n (-1) = (ZMod.χ₄ n : ℂ) := by
    simpa only [Int.cast_neg, Int.cast_one, jacobiSym.at_neg_one ho] using
      jacobiValue_intCast (n := n) (-1)
  rw [h]
  split_ifs with h1
  · rw [ZMod.χ₄_nat_one_mod_four h1, Int.cast_one]
  · have h3 : n % 4 = 3 := by have := Nat.odd_iff.mp ho; omega
    rw [ZMod.χ₄_nat_three_mod_four h3, Int.cast_neg, Int.cast_one]

theorem jacobi_gauss_sum (ho : Odd n) (hs : Squarefree n) :
    ∑ x : ZMod n, jacobiValue n x * ZMod.stdAddChar x =
      (if n % 4 = 1 then 1 else I) * (√n : ℝ) := by
  rw [← jacobi_square_sum ho hs _ ZMod.injective_stdAddChar, std_square_sum, odd_phase ho]

theorem nat_cpow_half (m : ℕ) :
    (m : ℂ) ^ (1 / 2 : ℂ) = (↑(√m : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow m.cast_nonneg]
  norm_num

/-- This includes the trivial character at modulus one. -/
theorem jacobi_rootNumber (χ : DirichletCharacter ℂ n)
    (hχ : ∀ k : ℕ, χ k = (jacobiSym (k : ℤ) n : ℂ))
    (ho : Odd n) (hs : Squarefree n) : χ.rootNumber = 1 := by
  have h (x : ZMod n) : χ x = jacobiValue n x := by
    conv_lhs => rw [← x.natCast_zmod_val, hχ]
    rfl
  have hp : χ.Even ↔ n % 4 = 1 := by
    rw [DirichletCharacter.Even, h, jacobiValue_neg_one ho]
    split_ifs with he <;> norm_num [he]
  have hn : (↑(√n : ℝ) : ℂ) ≠ 0 := by
    exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  rw [DirichletCharacter.rootNumber, gaussSum, nat_cpow_half, if_congr hp rfl rfl]
  simp only [h, jacobi_gauss_sum ho hs]
  split_ifs <;> simp [mul_div_cancel_left₀, I_ne_zero, hn]

#print axioms jacobi_gauss_sum
#print axioms jacobi_rootNumber
end PrimeTwists.Moment
