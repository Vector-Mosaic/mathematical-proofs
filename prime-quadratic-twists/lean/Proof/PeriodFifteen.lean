import ThirtyTwo
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-!
# The difference of the two period points

The two transition equations determine the product of the parameters
in terms of their sum. They also determine the sum of the ordinates,
which occurs in the slope for subtraction on the congruent number curve.
-/

namespace PrimeTwists.Congruent
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

private theorem difference_x (P Q : (E.model⁄ℂ).toAffine.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hne : P.xCoord ≠ Q.xCoord) :
    (P - Q).xCoord = ((P.yCoord + Q.yCoord) / (P.xCoord - Q.xCoord))^2 -
      P.xCoord - Q.xCoord := by
  have h : P.xCoord ≠ (-Q).xCoord := by rwa [Point.xCoord_neg]
  rw [sub_eq_add_neg]
  conv_lhs => rw [← Point.some_coords hP, ← Point.some_coords (neg_ne_zero.mpr hQ)]
  rw [Point.add_of_X_ne h, Point.xCoord_some, slope_of_X_ne h, Point.xCoord_neg,
    Point.yCoord_neg hQ, negY, addX]
  simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂, map_a₃, ShortCurve.model,
    map_zero, zero_mul, sub_zero, sub_neg_eq_add, add_zero]

private theorem ordinate_sum (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (h₀ : u*v^2 = (u+4)^2) (h₁ : v*u^2 = (v+4)^2) (h : u*v + u + v + 8 = 0) :
    (v+4)*v*(u-4)/(8*u*(u+4)) + (u+4)*u*(v-4)/(8*v*(v+4)) = -(u*v)/4 := by
  have hu' : u+4 ≠ 0 := fun he => (mul_ne_zero hu (pow_ne_zero 2 hv))
    (by rw [h₀, he, zero_pow (by decide)])
  have hv' : v+4 ≠ 0 := fun he => (mul_ne_zero hv (pow_ne_zero 2 hu))
    (by rw [h₁, he, zero_pow (by decide)])
  field_simp
  linear_combination 4 * (-u^2*(v-4)*h₀ - v^2*(u-4)*h₁ + 4*(u*v)^2*h)

/-- The two distinct parameters on the period-two orbit give difference coordinate 5/4. -/
theorem period_fifteen (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hne : u ≠ v)
    (h₀ : u*v^2 = (u+4)^2) (h₁ : v*u^2 = (v+4)^2)
    (P Q : (E.model⁄ℂ).toAffine.Point)
    (hx : P.xCoord = v/4) (hy : P.yCoord = (v+4)*v*(u-4)/(8*u*(u+4)))
    (hx' : Q.xCoord = u/4) (hy' : Q.yCoord = (u+4)*u*(v-4)/(8*v*(v+4))) :
    (P-Q).xCoord = 5/4 := by
  have h : u*v + u + v + 8 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h₁ - h₀
  have hs : (u+v)^2 + 9*(u+v) + 24 = 0 := by
    linear_combination ((u+v+2)*h - h₀ - h₁)/2
  have hP : P ≠ 0 := fun e => (div_ne_zero hv (by norm_num : (4 : ℂ) ≠ 0))
    (by rw [← hx, e, Point.xCoord_zero])
  have hQ : Q ≠ 0 := fun e => (div_ne_zero hu (by norm_num : (4 : ℂ) ≠ 0))
    (by rw [← hx', e, Point.xCoord_zero])
  have hd : v/4 - u/4 ≠ 0 := by
    rw [← sub_div]
    exact div_ne_zero (sub_ne_zero.mpr hne.symm) (by norm_num)
  have hxne : P.xCoord ≠ Q.xCoord := by rw [hx,hx']; exact sub_ne_zero.mp hd
  rw [difference_x P Q hP hQ hxne, hx, hx', hy, hy', ordinate_sum u v hu hv h₀ h₁ h]
  rw [← sub_div, div_div_div_cancel_right₀ (by norm_num : (4 : ℂ) ≠ 0)]
  have hd' := sub_ne_zero.mpr hne.symm
  field_simp
  linear_combination (4*u*v-12)*h + (4-u-v)*hs

#print axioms period_fifteen
end PrimeTwists.Congruent
