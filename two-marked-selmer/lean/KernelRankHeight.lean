import Packing
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From rational points to vectors of dimension exactly the Mordell--Weil rank

Take the integral coordinates on the quotient by torsion. A square root of
the Néron--Tate Gram matrix changes coordinates so their ordinary Euclidean
inner product equals the pairing. The whole construction is additive, hence
it also handles differences of points and the chord relation on marks.
-/

noncomputable section
namespace TwoMarked.Packing

open Matrix WeierstrassCurve WeierstrassCurve.Affine
open scoped MatrixOrder RealInnerProductSpace

variable (W : WeierstrassCurve ℚ)

/-- The target has the free rank of the group of rational points. -/
abbrev HeightSpace := EuclideanSpace ℝ (Fin (Module.finrank ℤ W.toAffine.Point))

theorem heightSpace_finrank : Module.finrank ℝ (HeightSpace W) =
    Module.finrank ℤ W.toAffine.Point := by
  simp [HeightSpace]

variable [W.IsElliptic]

private theorem exists_heightVector :
    ∃ f : W.toAffine.Point →+ HeightSpace W, ∀ P Q,
      ⟪f P, f Q⟫ = neronTatePairing W.toAffine P Q := by
  let b := Module.finBasisOfFinrankEq ℤ (PointModTorsion W.toAffine)
    (show Module.finrank ℤ (PointModTorsion W.toAffine) = Module.finrank ℤ W.toAffine.Point from
      finrank_quotient_eq_of_le_torsion le_rfl)
  let z := (b.equivFun.toLinearMap).comp (Submodule.torsion ℤ W.toAffine.Point).mkQ
  let v := fun P i => (z P i : ℝ)
  have hG := (posDef_neronTateGramMatrix W.toAffine b).posSemidef
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.nonneg
  let f : W.toAffine.Point →+ HeightSpace W := {
    toFun := fun P => WithLp.toLp 2 (B *ᵥ v P)
    map_zero' := by
      have hv : v 0 = 0 := by ext i; simp [v]
      rw [hv, mulVec_zero, WithLp.toLp_zero]
    map_add' := by
      intro P Q
      have hv : v (P + Q) = v P + v Q := by ext i; simp [v]
      rw [hv, mulVec_add, WithLp.toLp_add] }
  refine ⟨f, fun P Q => ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  change (B *ᵥ v P) ⬝ᵥ (B *ᵥ v Q) = _
  rw [← Matrix.vecMul_transpose B (v P), ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hBT : Bᵀ * B = neronTateGramMatrix W.toAffine b := by
    simpa [Matrix.star_eq_conjTranspose] using hB.symm
  rw [hBT]
  change (fun i => (z P i : ℝ)) ⬝ᵥ neronTateGramMatrix W.toAffine b *ᵥ
    (fun i => (z Q i : ℝ)) = _
  rw [neronTateGramMatrix_dotProduct_mulVec]
  simp only [z, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Submodule.mkQ_apply, neronTatePairingModTorsion_mk]

/-- Rational points as canonical height vectors. -/
def heightVector : W.toAffine.Point →+ HeightSpace W := (exists_heightVector W).choose

theorem heightVector_inner (P Q : W.toAffine.Point) :
    ⟪heightVector W P, heightVector W Q⟫ = neronTatePairing W.toAffine P Q :=
  (exists_heightVector W).choose_spec P Q

theorem heightVector_norm_sq (P : W.toAffine.Point) :
    ‖heightVector W P‖ ^ 2 = P.canonicalHeight := by
  rw [← real_inner_self_eq_norm_sq, heightVector_inner, neronTatePairing_self]

theorem heightVector_ne_zero (P : W.toAffine.Point) :
    heightVector W P ≠ 0 ↔ ¬IsOfFinAddOrder P := by
  rw [← P.canonicalHeight_eq_zero_iff_isOfFinAddOrder, ← heightVector_norm_sq]
  simp

def heightDirection (P : W.toAffine.Point) : HeightSpace W :=
  direction (heightVector W P)

theorem heightDirection_unit {P : W.toAffine.Point} (h : ¬IsOfFinAddOrder P) :
    ‖heightDirection W P‖ = 1 :=
  direction_unit ((heightVector_ne_zero W P).mpr h)

theorem heightDirection_separated {P Q : W.toAffine.Point}
    (hP : ¬IsOfFinAddOrder P) (hQ : ¬IsOfFinAddOrder Q)
    (hsep : max P.canonicalHeight Q.canonicalHeight ≤ (P - Q).canonicalHeight) :
    ⟪heightDirection W P, heightDirection W Q⟫ ≤ 1/2 := by
  apply direction_separated ((heightVector_ne_zero W P).mpr hP) ((heightVector_ne_zero W Q).mpr hQ)
  rw [← map_sub, heightVector_norm_sq, heightVector_norm_sq, heightVector_norm_sq]
  exact hsep

theorem heightDirection_choose {P Q R : W.toAffine.Point}
    (hP : ¬IsOfFinAddOrder P) (hQ : ¬IsOfFinAddOrder Q) (hR : ¬IsOfFinAddOrder R)
    (h : P + Q + R = 0) :
    1/2 ≤ ⟪heightDirection W Q, -heightDirection W P⟫ ∨
    1/2 ≤ ⟪heightDirection W R, -heightDirection W P⟫ ∨
    1/2 ≤ ⟪heightDirection W R, -heightDirection W Q⟫ := by
  apply choose_pair ((heightVector_ne_zero W P).mpr hP) ((heightVector_ne_zero W Q).mpr hQ)
    ((heightVector_ne_zero W R).mpr hR)
  rw [← map_add, ← map_add, h, map_zero]

end TwoMarked.Packing

#print axioms TwoMarked.Packing.heightVector_norm_sq
#print axioms TwoMarked.Packing.heightDirection_separated
#print axioms TwoMarked.Packing.heightDirection_choose

