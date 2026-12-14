module

public import PrimeTwists.Tate

@[expose] public section

/-!
# The rational model with a chosen 2-torsion point
-/

noncomputable section
namespace PrimeTwists.IsogenyTwo

open scoped Classical WeierstrassCurve
open WeierstrassCurve.Affine Tate

/-- The chosen rational point of order two is at the origin. -/
def curve (a b : ℚ) : WeierstrassCurve ℚ := ⟨0, a, 0, b, 0⟩

abbrev target (a b : ℚ) := curve (-2 * a) (a ^ 2 - 4 * b)

variable (a b : ℚ) (hb : b ≠ 0) (hd : a ^ 2 - 4 * b ≠ 0)

theorem discriminant : (curve a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈ curve
  simp only
  ring

include hb hd in
theorem elliptic : (curve a b).IsElliptic := by
  constructor
  rw [discriminant]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ hb)) hd)

include hb hd in
theorem target_elliptic : (target a b).IsElliptic := by
  refine elliptic _ _ hd ?_
  rw [show (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b by ring]
  exact mul_ne_zero (by norm_num) hb

include hb in
theorem nonsingular_T : ((curve a b)⁄K).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_zero]
  change algebraMap ℚ K 0 = 0 ∧
    (algebraMap ℚ K 0 ≠ 0 ∨ algebraMap ℚ K b ≠ 0)
  exact ⟨map_zero _, Or.inr ((map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr hb)⟩

def T : Points (curve a b) := Point.some 0 0 (nonsingular_T a b hb)

theorem T_ne_zero : T a b hb ≠ 0 := Point.some_ne_zero _

theorem two_T : (2 : ℕ) • T a b hb = 0 := by
  rw [two_smul, T]
  apply Point.add_self_of_Y_eq
  change 0 = -0 - algebraMap ℚ K 0 * 0 - algebraMap ℚ K 0
  simp

theorem act_T (σ : GQ) : act (curve a b) σ (T a b hb) = T a b hb := by
  change Point.map (W' := curve a b) σ.toAlgHom (T a b hb) = T a b hb
  simp [Point.map_some, T]

theorem equation (x y : K) : ((curve a b)⁄K).toAffine.Equation x y ↔
    y ^ 2 = x ^ 3 + algebraMap ℚ K a * x ^ 2 + algebraMap ℚ K b * x := by
  rw [equation_iff]
  change y ^ 2 + algebraMap ℚ K 0 * x * y + algebraMap ℚ K 0 * y =
    x ^ 3 + algebraMap ℚ K a * x ^ 2 + algebraMap ℚ K b * x + algebraMap ℚ K 0 ↔ _
  simp

#print axioms elliptic
#print axioms target_elliptic
#print axioms two_T
#print axioms act_T
#print axioms equation

end PrimeTwists.IsogenyTwo
