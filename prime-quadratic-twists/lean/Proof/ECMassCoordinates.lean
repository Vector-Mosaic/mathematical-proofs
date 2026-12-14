import ECMassForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Integral coordinates on the group of elliptic-curve maps

The polar Gram matrix evaluates to twice the degree. Basis coordinates
therefore identify the exact degree ball, including zero, with the
integer points of its ellipsoid.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open Matrix TauCeti Isogeny

variable {K : Type} [Field K] {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]
    {d : ℕ} (b : Module.Basis (Fin d) ℤ (Maps W V))

theorem gram_polar : gram b = LinearMap.BilinForm.toMatrix b
    (Hom.degreeForm W.toAffine V.toAffine).polarBilin := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply]
  rfl

theorem gram_symm : (gram b).IsSymm := by
  ext i j
  rw [gram_polar, transpose_apply, LinearMap.BilinForm.toMatrix_apply,
    LinearMap.BilinForm.toMatrix_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]

theorem gram_eval (x : Fin d → ℤ) :
    x ⬝ᵥ (gram b *ᵥ x) = 2 * ((b.equivFun.symm x).degree : ℤ) := by
  rw [gram_polar, LinearMap.BilinForm.dotProduct_toMatrix_mulVec,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, Hom.degreeForm_apply,
    two_smul, two_mul]

theorem gram_positive : ∀ x : Fin d → ℤ, x ≠ 0 → 0 < x ⬝ᵥ (gram b *ᵥ x) := by
  intro x hx
  have h : b.equivFun.symm x ≠ 0 := fun he =>
    hx (b.equivFun.symm.injective (he.trans (map_zero _).symm))
  rw [gram_eval]
  exact mul_pos two_pos (Hom.degreeForm_posDef _ h)

def ball_equiv (n : ℕ) : degreeBall W V n ≃ Ellipsoid (gram b) n :=
  Equiv.subtypeEquiv b.equivFun.toEquiv fun f => by
    change f.degree ≤ n ^ 2 ↔ b.equivFun f ⬝ᵥ (gram b *ᵥ b.equivFun f) ≤ 2 * (n : ℤ)^2
    rw [gram_eval, LinearEquiv.symm_apply_apply, mul_le_mul_iff_right₀ (by decide : (0 : ℤ) < 2)]
    exact_mod_cast Iff.rfl

#print axioms gram_symm
#print axioms gram_positive
#print axioms ball_equiv
end PrimeTwists.Elliptic.Mass
