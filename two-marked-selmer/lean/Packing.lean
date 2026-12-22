import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reducing the partner mark to a code of cosine one third

The mark vectors sum to zero. One of the first two vectors thus gives a cap of
axial coordinate at least one half for a partner. Shift the cap into a smaller
ball, lift that ball to a sphere in one extra dimension and rescale. This loses
no index, even for a point on the axis. -/

noncomputable section
open scoped RealInnerProductSpace
namespace TwoMarked.Packing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The direction of a nonzero height vector. -/
def direction (x : E) : E := ‖x‖⁻¹ • x

theorem direction_unit {x : E} (hx : x ≠ 0) : ‖direction x‖ = 1 := by
  rw [direction, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem direction_inner {x y : E} :
    ⟪direction x, direction y⟫ = ⟪x, y⟫ / (‖x‖ * ‖y‖) := by
  rw [direction, direction, real_inner_smul_left, real_inner_smul_right,
    div_eq_mul_inv, mul_inv]
  ring

/-- If the squared norm is the canonical height, the hypothesis here is exactly
the height separation required within each local cell. -/
theorem direction_separated {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : max (‖x‖ ^ 2) (‖y‖ ^ 2) ≤ ‖x - y‖ ^ 2) :
    ⟪direction x, direction y⟫ ≤ 1 / 2 := by
  rw [direction_inner, div_le_iff₀
    (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))]
  rw [norm_sub_sq_real, max_le_iff] at h
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · nlinarith [h.2, mul_le_mul_of_nonneg_left hxy (norm_nonneg x)]
  · nlinarith [h.1, mul_le_mul_of_nonneg_right hyx (norm_nonneg y)]

private theorem outside_cap {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ¬ 1/2 ≤ ⟪direction y, -direction x⟫) :
    -(‖x‖ * ‖y‖) < 2 * ⟪x, y⟫ := by
  rw [inner_neg_right, real_inner_comm, direction_inner] at h
  have h' : -(1/2) < ⟪x, y⟫ / (‖x‖ * ‖y‖) := by linarith
  have := (lt_div_iff₀ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))).mp h'
  linarith

/-- The first or second mark can always be retained, with the other or the
third as partner. The axis of the cap is opposite to the retained direction. -/
theorem choose_pair {x y z : E} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hsum : x + y + z = 0) :
    1/2 ≤ ⟪direction y, -direction x⟫ ∨
    1/2 ≤ ⟪direction z, -direction x⟫ ∨
    1/2 ≤ ⟪direction z, -direction y⟫ := by
  by_contra h
  have hxy := outside_cap hx hy (fun h' => h (.inl h'))
  have hxz := outside_cap hx hz (fun h' => h (.inr (.inl h')))
  have hyz := outside_cap hy hz (fun h' => h (.inr (.inr h')))
  have h0 : ‖x + y + z‖ ^ 2 = 0 := by simp [hsum]
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left] at h0
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]

/-- Shift by half the axis, then supply the missing square norm in one new
coordinate. This map is used only on the unit sphere inside the cap. -/
def lifted (z v : E) : WithLp 2 (E × ℝ) :=
  Real.sqrt (4/3) • WithLp.toLp 2 (v - (1/2 : ℝ) • z, Real.sqrt (⟪v,z⟫ - 1/2))

private theorem lifted_inner {z : E} (hz : ‖z‖ = 1) (v w : E) :
    ⟪lifted z v, lifted z w⟫ =
      4/3 * (⟪v,w⟫ - (⟪v,z⟫ + ⟪w,z⟫)/2 + 1/4
        + Real.sqrt (⟪v,z⟫ - 1/2) * Real.sqrt (⟪w,z⟫ - 1/2)) := by
  rw [lifted, lifted, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← sq, Real.sq_sqrt (by norm_num), WithLp.prod_inner_apply]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, Real.inner_apply]
  rw [real_inner_comm z w, real_inner_self_eq_norm_sq, hz]
  ring

theorem lifted_unit {z v : E} (hz : ‖z‖ = 1) (hv : ‖v‖ = 1)
    (hc : 1/2 ≤ ⟪v,z⟫) : ‖lifted z v‖ = 1 := by
  have h := lifted_inner hz v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv,
    ← sq, Real.sq_sqrt (sub_nonneg.mpr hc)] at h
  nlinarith [norm_nonneg (lifted z v)]

/-- The extra coordinate cannot decrease the distance after translation. -/
theorem lifted_separated {z v w : E} {u : ℝ} (hz : ‖z‖ = 1)
    (hv : 1/2 ≤ ⟪v,z⟫) (hw : 1/2 ≤ ⟪w,z⟫) (h : ⟪v,w⟫ ≤ u) :
    ⟪lifted z v, lifted z w⟫ ≤ (4*u - 1)/3 := by
  rw [lifted_inner hz]
  nlinarith [sq_nonneg (Real.sqrt (⟪v,z⟫ - 1/2) - Real.sqrt (⟪w,z⟫ - 1/2)),
    Real.sq_sqrt (sub_nonneg.mpr hv), Real.sq_sqrt (sub_nonneg.mpr hw)]

theorem cap_code {ι : Type*} {u : ℝ} (v : ι → E) (z : E) (hz : ‖z‖ = 1)
    (hv : ∀ i, ‖v i‖ = 1) (hc : ∀ i, 1/2 ≤ ⟪v i,z⟫)
    (h : ∀ i j, i ≠ j → ⟪v i,v j⟫ ≤ u) :
    (∀ i, ‖lifted z (v i)‖ = 1) ∧
    (∀ i j, i ≠ j → ⟪lifted z (v i), lifted z (v j)⟫ ≤ (4*u - 1)/3) :=
  ⟨fun i => lifted_unit hz (hv i) (hc i),
    fun i j hij => lifted_separated hz (hc i) (hc j) (h i j hij)⟩

theorem lifted_finrank [FiniteDimensional ℝ E] :
    Module.finrank ℝ (WithLp 2 (E × ℝ)) = Module.finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq, Module.finrank_prod,
    Module.finrank_self]

end TwoMarked.Packing
