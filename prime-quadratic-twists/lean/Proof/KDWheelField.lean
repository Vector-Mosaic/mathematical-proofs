import Mathlib

/-!
# A quadratic field acting on a two-dimensional vector space

The coordinate a + b ω acts by a + b θ where θ² = θ - c.
The norm identity proves invertibility directly from the discriminant.
-/
noncomputable section
namespace PrimeTwists.Descent.Wheel
open Module QuadraticAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

abbrev Quad (c : F) := QuadraticAlgebra F (-c) 1

theorem quad_isField {c : F} (hn : ¬ IsSquare (1 - 4 * c)) : IsField (Quad c) := by
  refine ⟨exists_pair_ne _, mul_comm, ?_⟩
  intro x hx
  apply IsUnit.exists_right_inv
  rw [isUnit_iff_norm_isUnit, isUnit_iff_ne_zero, norm_def]
  intro h
  by_cases hi : x.im = 0
  · have hr : x.re = 0 := by simpa [hi] using h
    exact hx (QuadraticAlgebra.ext hr hi)
  · apply hn
    refine ⟨(2 * x.re + x.im) / x.im, ?_⟩
    field_simp
    linear_combination -4 * h

variable (θ : V →ₗ[F] V) {c : F} (hθ : ∀ v, θ (θ v) = θ v - c • v)

def action : Quad c →ₐ[F] Module.End F V :=
  QuadraticAlgebra.lift ⟨θ, by
    ext v
    change θ (θ v) = (-c) • v + (1 : F) • θ v
    rw [hθ, neg_smul, one_smul, sub_eq_add_neg, add_comm]⟩

theorem action_apply (z : Quad c) (v : V) :
    action θ hθ z v = z.re • v + z.im • θ v := rfl

theorem action_commuting (g : V ≃ₗ[F] V) (h : ∀ v, g (θ v) = θ (g v))
    (z : Quad c) (v : V) :
    g (action θ hθ z v) = action θ hθ z (g v) := by
  simp only [action_apply, map_add, map_smul, h]

theorem action_conjugating (g : V ≃ₗ[F] V) (h : ∀ v, g (θ v) = g v - θ (g v))
    (z : Quad c) (v : V) :
    g (action θ hθ z v) = action θ hθ (star z) (g v) := by
  simp only [action_apply, map_add, map_smul, h, re_star, im_star, smul_add, smul_neg,
    one_mul, add_smul, neg_smul, sub_eq_add_neg, add_assoc]

#print axioms quad_isField
#print axioms action_conjugating
end PrimeTwists.Descent.Wheel
