import UpperCubic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Short division cubic in integral coordinates

The change in x is the same one used for the integral points. Its
discriminant therefore has the correct factor even at 2 and 3.
-/
noncomputable section
open Polynomial TwoMarked.UpperBound IntermediateField
namespace TwoMarked.Division

def coeff (x : Label) : ℤ × ℤ := (-27*(model x).c₄, -54*(model x).c₆)

def poly (x : Label) : Cubic ℤ := ⟨1,0,(coeff x).1,(coeff x).2⟩

theorem discr_eq (x : Label) : (poly x).discr = 136048896 * (model x).Δ := by
  simp only [poly, coeff, Cubic.discr]
  linear_combination -78732 * (model x).c_relation

theorem root_shift {K : Type} [Field K] [CharZero K] (x : Label) (z : K) :
    (36*z+3*(x.1 : K)^2)^3 +
      (coeff x).1 * (36*z+3*(x.1 : K)^2) + (coeff x).2 =
      36^3 * cubic x z := by
  simp only [coeff, model, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, cubic, third]
  push_cast
  ring

lemma eval_short {K : Type} [Field K] [CharZero K] (x : Label) (z : K) :
    aeval z (poly x).toPoly = z^3 + (coeff x).1*z + (coeff x).2 := by
  simp [poly, Cubic.toPoly]

theorem presents (x : Label) : Presents x (poly x) := by
  refine ⟨rfl,fun z hz => ⟨36*z+3*(x.1:AlgebraicClosure ℚ)^2,?_,?_⟩⟩
  · exact (eval_short x (36*z+3*(x.1:AlgebraicClosure ℚ)^2)).trans
      ((root_shift x z).trans (by rw [hz,mul_zero]))
  · apply le_antisymm
    · rw [adjoin_simple_le_iff]
      let u := 36*z+3*(x.1:AlgebraicClosure ℚ)^2
      have hi : z = (u - 3*(x.1:AlgebraicClosure ℚ)^2)/36 := by
        unfold u
        ring
      change z ∈ ℚ⟮u⟯
      rw [hi]
      exact div_mem (sub_mem (mem_adjoin_simple_self ℚ u)
        (mul_mem (by simp) (pow_mem (intCast_mem _ _) _))) (by simp)
    · rw [adjoin_simple_le_iff]
      exact add_mem (mul_mem (by simp) (mem_adjoin_simple_self ℚ z))
        (mul_mem (by simp) (pow_mem (intCast_mem _ _) _))

end TwoMarked.Division
