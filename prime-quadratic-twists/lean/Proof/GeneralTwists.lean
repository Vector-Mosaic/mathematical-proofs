import PrimeTwists

/-!
# Quadratic twists of general rational Weierstrass equations

The twist by the quadratic algebra with equation X² − d has parameters
(t,n) = (0,−d), hence discriminant 4d. Its presentation in short form
is obtained by transporting the original coordinate change through the
twist and then removing the square factor 4 by a rational rescaling.
-/

noncomputable section

namespace PrimeTwists

open WeierstrassCurve

theorem general_twist_elliptic (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (d : ℚ) (hd : d ≠ 0) : (W.quadraticTwistOf 0 (-d)).IsElliptic := by
  apply W.isElliptic_quadraticTwistOf
  rw [show (0 : ℚ) ^ 2 - 4 * -d = 4 * d by ring]
  exact mul_ne_zero (by norm_num) hd

/-- For a trace-zero twisting generator the off-diagonal translations disappear. -/
theorem general_twist_change {A : Type*} [CommRing A] (W : WeierstrassCurve A)
    (C : VariableChange A) (d : A) :
    (⟨C.u, 4 * d * C.r, 0, 0⟩ : VariableChange A) • W.quadraticTwistOf 0 (-d) =
      (C • W).quadraticTwistOf 0 (-d) := by
  ext <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, a₁_quadraticTwistOf, a₂_quadraticTwistOf, a₃_quadraticTwistOf,
      a₄_quadraticTwistOf, a₆_quadraticTwistOf] <;> ring

def generalTwistChange (W : WeierstrassCurve ℚ) (d : ℚ) : VariableChange ℚ :=
  (⟨Units.mk0 2 (by norm_num), 0, 0, 0⟩ : VariableChange ℚ) *
    ⟨W.toShortNF.u, 4 * d * W.toShortNF.r, 0, 0⟩

theorem general_twist_model (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (d : ℚ) (hd : d ≠ 0) :
    generalTwistChange W d • W.quadraticTwistOf 0 (-d) =
      ((ShortCurve.ofWeierstrass W).twist d hd).model := by
  rw [generalTwistChange, mul_smul, general_twist_change, ← ShortCurve.model_ofWeierstrass]
  ext <;> norm_num [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, ShortCurve.model, ShortCurve.twist] <;> ring

/-- Isomorphism of the full rational point groups, including their torsion. -/
def generalTwistEquiv (W : WeierstrassCurve ℚ) [W.IsElliptic] (d : ℚ) (hd : d ≠ 0) :
    (W.quadraticTwistOf 0 (-d)).toAffine.Point ≃+
      ((ShortCurve.ofWeierstrass W).twist d hd).model.toAffine.Point :=
  (Affine.Point.addEquivVariableChange (W.quadraticTwistOf 0 (-d))
    (generalTwistChange W d)).symm.trans
    (AddEquiv.cast (M := fun E : WeierstrassCurve ℚ => E.toAffine.Point)
      (general_twist_model W d hd))

theorem general_twist_rank (W : WeierstrassCurve ℚ) [W.IsElliptic] (d : ℚ) (hd : d ≠ 0) :
    Module.rank ℤ (W.quadraticTwistOf 0 (-d)).toAffine.Point =
      ((ShortCurve.ofWeierstrass W).twist d hd).rank :=
  (generalTwistEquiv W d hd).toIntLinearEquiv.rank_eq

#print axioms general_twist_elliptic
#print axioms general_twist_rank

end PrimeTwists
