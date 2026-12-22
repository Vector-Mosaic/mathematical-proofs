import QuarticGapChoices

/-!
# Uniqueness of the line above a simple nodal quartic

The double root is at (1,0) after centering. The other two roots are
simple, including when one lies at infinity. The norm of the linear
coefficient in the centered chart is at most that of the discriminant.
-/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit Glue
variable {p : ℕ} [Fact p.Prime]

structure Centered (f : Q ℚ_[p]) : Prop where
  a : ‖f.a‖ < 1
  b : ‖f.b‖ ≤ ‖disc f‖
  c : ‖f.c‖ = 1
  simple : ‖f.d^2 - 4*f.c*f.e‖ = 1
  bad : ‖disc f‖ < 1

namespace Centered

lemma add_lt {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x+y‖ < r := (Padic.nonarchimedean _ _).trans_lt (max_lt hx hy)

lemma sub_lt {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖x-y‖ < r := by
  rw [sub_eq_add_neg]
  exact add_lt hx (by rwa [norm_neg])

lemma lt_mul_one {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ ≤ 1) :
    ‖x*y‖ < r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans_lt hx

lemma one_mul_lt {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < r) :
    ‖x*y‖ < r := by
  rw [mul_comm]
  exact lt_mul_one hy hx

lemma three : ‖(3 : ℚ_[p])‖ ≤ 1 := by
  rw [show (3:ℚ_[p]) = 1 + 1 + 1 by ring]
  apply LocalLift.add_le (LocalLift.add_le norm_one.le norm_one.le) norm_one.le

lemma four : ‖(4 : ℚ_[p])‖ ≤ 1 := by
  rw [show (4:ℚ_[p]) = 3 + 1 by ring]
  exact LocalLift.add_le three norm_one.le

theorem no_reverse {f : Q ℚ_[p]} (hf : Centered f) {z : ℚ_[p]} (hz : ‖z‖ ≤ 1)
    (ha : ‖(shear (flip f) z).a‖ < 1) (hb : ‖(shear (flip f) z).b‖ < 1) : False := by
  have hsmall := hf.b.trans_lt hf.bad
  have hval : ‖f.e + f.d*z + f.c*z^2‖ < 1 := by
    have h := sub_lt (sub_lt ha (lt_mul_one hf.a (LocalLift.pow_le hz 4)))
      (lt_mul_one hsmall (LocalLift.pow_le hz 3))
    simp only [shear,flip, add_sub_cancel_right] at h
    exact h
  have hder : ‖f.d + 2*f.c*z‖ < 1 := by
    have h := sub_lt (sub_lt hb (lt_mul_one (one_mul_lt four hf.a) (LocalLift.pow_le hz 3)))
      (lt_mul_one (one_mul_lt three hsmall) (LocalLift.pow_le hz 2))
    simp only [shear,flip, add_sub_cancel_right] at h
    exact h
  have he : ‖f.d^2 - 4*f.c*f.e‖ < 1 := by
    rw [show f.d^2 - 4*f.c*f.e = (f.d + 2*f.c*z)*(f.d + 2*f.c*z) -
      (4*f.c)*(f.e + f.d*z + f.c*z^2) by ring]
    exact sub_lt (lt_mul_one hder hder.le) (one_mul_lt (LocalLift.mul_le four hf.c.le) hval)
  exact hf.simple.not_lt he

theorem slope_bound {f : Q ℚ_[p]} (hf : Centered f) (hint : Integral f) (h2 : ‖(2:ℚ_[p])‖ = 1)
    {z : ℚ_[p]} (hz : ‖z‖ < 1) {r : ℝ} (hr : ‖disc f‖ ≤ r)
    (hb : ‖(shear f z).b‖ ≤ r) : ‖z‖ ≤ r := by
  by_contra! hrz
  have hpow : ‖z^2‖ < ‖z‖ := by
    rw [norm_pow,sq]
    exact mul_lt_of_lt_one_right ((norm_nonneg _).trans_lt (hr.trans_lt hrz)) hz
  have hpow' : ‖z^3‖ < ‖z‖ := by rw [pow_succ]; exact lt_mul_one hpow hz.le
  have hu := sub_lt
    (sub_lt (sub_lt (hb.trans_lt hrz) (one_mul_lt (LocalLift.mul_le four hint.2.2.2.2) hpow'))
      (one_mul_lt (LocalLift.mul_le three hint.2.2.2.1) hpow))
    (hf.b.trans_lt (hr.trans_lt hrz))
  simp only [shear, add_sub_cancel_right, add_sub_cancel_left, norm_mul, h2, hf.c,one_mul] at hu
  exact lt_irrefl _ hu

end Centered
end TwoMarked.QuarticGap
