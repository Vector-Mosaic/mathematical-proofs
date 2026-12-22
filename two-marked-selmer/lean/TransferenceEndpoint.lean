import TransferenceLift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Integer row lines and the singular-flag conditions -/

namespace TwoMarked.Flags

open TwoMarked.Transference Finset
open scoped Classical

variable {p : ℕ}

/-- Each nonzero lift of a vector in the reduced line has length at
least p^0.49 in the ordinary Euclidean metric. -/
def Balanced (ℓ : Flag p) : Prop :=
  ∀ (i : Fin 4) (v : Fin 2 → ℤ), v ≠ 0 →
    (p : ℤ) ∣ (lift ℓ i 0 * v 1 - lift ℓ i 1 * v 0) →
    (p : ℝ)^((49 : ℝ)/100) ≤ Real.sqrt ((v 0 : ℝ)^2 + (v 1 : ℝ)^2)

abbrev Row := Fin 2 → ℤ
abbrev Rows := Fin 2 → Row

def wedge (u v : Row) : ℤ := u 0 * v 1 - u 1 * v 0

def line (a : Option (ZMod p)) : Row :=
  match a with
  | some t => ![1, (t.val : ℤ)]
  | none => ![0, 1]

theorem lift_line (ℓ : Flag p) (i : Fin 4) : lift ℓ i = line (ℓ i) := rfl

/-- A pair of rows with determinant divisible by p lies in a common
projective line modulo p. -/
theorem row_direction [Fact p.Prime] (M : Rows)
    (hd : (p : ℤ) ∣ wedge (M 0) (M 1)) :
    ∃ a : Option (ZMod p), ∀ i, (p : ℤ) ∣ wedge (line a) (M i) := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  simp only [wedge, Int.cast_sub, Int.cast_mul, sub_eq_zero] at e
  by_cases h : (M 0 0 : ZMod p) = 0
  · by_cases h' : (M 1 0 : ZMod p) = 0
    · refine ⟨none, ?_⟩
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      fin_cases i <;> simp [wedge, line, h, h']
    · have h₁ : (M 0 1 : ZMod p) = 0 := by
        rw [h, zero_mul] at e
        exact (mul_eq_zero.mp e.symm).resolve_right h'
      refine ⟨some ((M 1 1 : ZMod p) / (M 1 0 : ZMod p)), ?_⟩
      intro i
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      fin_cases i <;> simp [wedge, line, h, h₁, div_mul_cancel₀ _ h']
  · refine ⟨some ((M 0 1 : ZMod p) / (M 0 0 : ZMod p)), ?_⟩
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    fin_cases i
    · simp [wedge, line, div_mul_cancel₀ _ h]
    · simp [wedge, line, sub_eq_zero]
      rw [div_mul_eq_mul_div, eq_div_iff h, mul_comm]
      exact e

end TwoMarked.Flags

