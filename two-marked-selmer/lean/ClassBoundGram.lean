import Mathlib

/-!
# A ternary reduction inequality

Let x,y,z be an ordered basis minimizing the product of lengths and let
A,B,C be their squared lengths. Write p,q,r for twice the scalar products
of xy,xz,yz respectively. Single shears bound |p| and |q| by A and |r|
by B. The four changes z ↦ z ± x ± y imply |p|+|q|+|r| ≤ A+B whenever
pqr is negative. Thus 3|pqr| ≤ AB(|p|+|q|+|r|) ≤ 2ABC in the only case
when the mixed term can reduce the determinant.
-/

namespace TwoMarked.ClassBound.Reduce

structure Relations (A B C p q r : ℝ) : Prop where
  nonneg : 0 ≤ A
  first : A ≤ B
  second : B ≤ C
  xy : |p| ≤ A
  xz : |q| ≤ A
  yz : |r| ≤ B
  pp : 0 ≤ A + B + p + q + r
  pn : 0 ≤ A + B - p + q - r
  np : 0 ≤ A + B - p - q + r
  nn : 0 ≤ A + B + p - q - r

variable {A B C p q r : ℝ}

private theorem neg_sign (h : Relations A B C p q r) (hp : p*q*r < 0) :
    |p| + |q| + |r| ≤ A + B := by
  rcases le_total 0 q with hq|hq <;> rcases le_total 0 r with hr|hr
  · have hn : p ≤ 0 := le_of_not_gt fun h =>
      hp.not_ge (mul_nonneg (mul_nonneg h.le hq) hr)
    rw [abs_of_nonpos hn,abs_of_nonneg hq,abs_of_nonneg hr]
    linarith only [h.nn]
  · have hn : 0 ≤ p := le_of_not_gt fun h =>
      hp.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h.le hq) hr)
    rw [abs_of_nonneg hn,abs_of_nonneg hq,abs_of_nonpos hr]
    linarith only [h.np]
  · have hn : 0 ≤ p := le_of_not_gt fun h =>
      hp.not_ge (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h.le hq) hr)
    rw [abs_of_nonneg hn,abs_of_nonpos hq,abs_of_nonneg hr]
    linarith only [h.pn]
  · have hn : p ≤ 0 := le_of_not_gt fun h =>
      hp.not_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h.le hq) hr)
    rw [abs_of_nonpos hn,abs_of_nonpos hq,abs_of_nonpos hr]
    linarith only [h.pp]

private theorem mixed (h : Relations A B C p q r) : -(2*A*B*C) ≤ 3*(p*q*r) := by
  have ha := h.nonneg
  have hb := ha.trans h.first
  have hc := hb.trans h.second
  rcases le_or_gt 0 (p*q*r) with hp|hp
  · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have h1 : |p| * |q| * |r| ≤ |p| * A*B :=
    mul_le_mul (mul_le_mul_of_nonneg_left h.xz (abs_nonneg _)) h.yz (abs_nonneg _)
      (by positivity)
  have h2 : |p| * |q| * |r| ≤ A* |q| * B :=
    mul_le_mul (mul_le_mul_of_nonneg_right h.xy (abs_nonneg _)) h.yz (abs_nonneg _)
      (by positivity)
  have h3 : |p| * |q| * |r| ≤ A*B* |r| :=
    mul_le_mul_of_nonneg_right (mul_le_mul h.xy (h.xz.trans h.first) (abs_nonneg _) ha)
      (abs_nonneg _)
  have hs := mul_le_mul_of_nonneg_right
    ((neg_sign h hp).trans (show A + B ≤ 2*C by linarith only [h.first,h.second]))
    (mul_nonneg ha hb)
  have he : |p| * |q| * |r| = -(p*q*r) := by rw [← abs_mul,← abs_mul,abs_of_neg hp]
  linarith only [h1,h2,h3,hs,he]

theorem product_bound (h : Relations A B C p q r) :
    A * B * C ≤ 12 * (A*B*C + (p*q*r - A*r^2 - B*q^2 - C*p^2)/4) := by
  have ha := h.nonneg
  have hb := ha.trans h.first
  have hc := hb.trans h.second
  have h1 : r^2 ≤ B*C := by
    rw [← sq_abs, sq]
    exact mul_le_mul h.yz (h.yz.trans h.second) (abs_nonneg _) hb
  have h2 : q^2 ≤ A*C := by
    rw [← sq_abs, sq]
    exact mul_le_mul h.xz (h.xz.trans (h.first.trans h.second)) (abs_nonneg _) ha
  have h3 : p^2 ≤ A*B := by
    rw [← sq_abs, sq]
    exact mul_le_mul h.xy (h.xy.trans h.first) (abs_nonneg _) ha
  linarith only [mixed h,mul_le_mul_of_nonneg_left h1 ha,
    mul_le_mul_of_nonneg_left h2 hb,mul_le_mul_of_nonneg_left h3 hc]

theorem det_bound (h : Relations A B C p q r) :
    A*B*C + (p*q*r - A*r^2 - B*q^2 - C*p^2)/4 ≤ 2*A*B*C := by
  have ha := h.nonneg
  have hb := ha.trans h.first
  have hc := hb.trans h.second
  have hh : p*q*r ≤ A*B*C := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul h.xy (h.xz.trans h.first) (abs_nonneg _) ha)
      (h.yz.trans h.second) (abs_nonneg _) (by positivity)
  linarith only [hh,mul_nonneg ha (sq_nonneg r),mul_nonneg hb (sq_nonneg q),
    mul_nonneg hc (sq_nonneg p),show 0 ≤ A*B*C by positivity]

end TwoMarked.ClassBound.Reduce
