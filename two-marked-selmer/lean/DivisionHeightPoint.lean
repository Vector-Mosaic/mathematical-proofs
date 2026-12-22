import PackingMarks
import ComponentShort
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# The short model and its labelled affine points

At the integral level the coordinate substitution multiplies the equation
by 6^6. Over every field of characteristic zero it is an admissible
Weierstrass change and induces an additive equivalence on all points.
-/

noncomputable section
namespace TwoMarked.Division
open WeierstrassCurve

def short (x : Label) := Component.short (coeff x).1 (coeff x).2

section
variable {R : Type*} [CommRing R]

def coordinates (x : Label) (t y : R) : R × R :=
  (36*t + 3*(x.1:R)^2, 216*y + 108*((x.1:R)*t + x.2.1))

theorem marked_coordinates (x : Label) (t : ℤ) :
    coordinates x t 0 = Packing.markedPoint x t := by
  simp [coordinates, Packing.markedPoint]

theorem coordinate_identity (x : Label) (t y : R) :
    (coordinates x t y).2^2 -
      ((coordinates x t y).1^3 + (coeff x).1*(coordinates x t y).1 + (coeff x).2) =
      6^6 * (y^2 + (x.1:R)*t*y + x.2.1*y -
        (t^3 + (model x).a₄*t + (model x).a₆)) := by
  simp only [coordinates, coeff, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, model]
  push_cast
  ring

theorem equation_to_short {x : Label} {t y : R}
    (h : ((model x).toAffine.baseChange R).Equation t y) :
    ((short x).toAffine.baseChange R).Equation (coordinates x t y).1 (coordinates x t y).2 := by
  rw [Affine.equation_iff] at h ⊢
  simp only [short, Component.short, Affine.baseChange, baseChange, WeierstrassCurve.map,
    model, algebraMap_int_eq, eq_intCast, Int.cast_zero, zero_mul, add_zero] at h ⊢
  apply sub_eq_zero.mp
  rw [coordinate_identity]
  exact mul_eq_zero_of_right _ (sub_eq_zero.mpr h)

end

theorem coefficients_below {N : ℕ} {x : Label} (hx : x ∈ below Set.univ N)
    (hN : 1 ≤ Nat.nthRoot 12 N) :
    |((coeff x).1:ℝ)| ≤ (40 * (Nat.nthRoot 12 N:ℝ))^4 ∧
    |((coeff x).2:ℝ)| ≤ (40 * (Nat.nthRoot 12 N:ℝ))^6 := by
  obtain ⟨_,hh,hd⟩ := mem_below.mp hx
  have hs : x ∈ family (2*Nat.nthRoot 12 N) :=
    mem_height.mpr ⟨hh.trans ((Nat.lt_pow_nthRoot_add_one (by decide : 12 ≠ 0) N).le.trans
      (Nat.pow_le_pow_left (by omega) 12)),hd⟩
  have h := Packing.coeff_size hs
  rw [← mul_assoc, show (20:ℕ)*2 = 40 by decide] at h
  simp only [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast h

theorem short_discriminant (x : Label) : (short x).Δ = 6^12 * (model x).Δ := by
  have h : (short x).Δ = 16 * (poly x).discr := by
    simp only [short, Component.short, poly, Cubic.discr, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [h, discr_eq]
  ring

section
variable (K : Type*) [Field K] [CharZero K]

def change (x : Label) : VariableChange K :=
  ⟨Units.mk0 6 (by norm_num), 3*(x.1:K)^2, 3*x.1, 108*x.2.1⟩

theorem change_eq (x : Label) :
    change K x • (short x).baseChange K = (model x).baseChange K := by
  ext <;>
    simp [change, short, Component.short, coeff, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, model,
      variableChange_def, baseChange, WeierstrassCurve.map, Units.val_inv_eq_inv_val] <;>
    ring

def pointEquiv [DecidableEq K] (x : Label) :
    ((model x).toAffine.baseChange K).Point ≃+ ((short x).toAffine.baseChange K).Point := by
  change ((model x).baseChange K).toAffine.Point ≃+ ((short x).baseChange K).toAffine.Point
  rw [← change_eq]
  exact Affine.Point.addEquivVariableChange _ _

end
end TwoMarked.Division
