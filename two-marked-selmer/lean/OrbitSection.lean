import OrbitBasic

/-! Explicit zero and point section calculations. -/
open Matrix hiding J
open Polynomial
noncomputable section
namespace TwoMarked.Orbit
set_option maxHeartbeats 3000000

variable {K : Type} [CommRing K]

theorem det_B0 (a b r s : K) : (B0 a b r s).det = r+2*s := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp [det_fin_three, B0, Fin.succAbove, Fin.ext_iff]
  ring

theorem det_CQ (a r s x y : K) : (CQ a r s x y).det = (-y)^2 * (r+2*s) := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp [det_fin_three, CQ, Fin.succAbove, Fin.ext_iff]
  ring

theorem gram_B0 (a b r s : K) : gram (B0 a b r s) =
    !![a,s-r,-r-s-r,-2*(a*r+b);
       -1,0,0,r-(-r-s);
       -1,0,0,r-s;
       0,1,1,a] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gram, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply] <;> simp [J, B0] <;> ring!

theorem gram_CQ (a r s x y : K) : gram (CQ a r s x y) =
    !![-a*y,y,y,-2*(r-x);
       -y*(-r-s-x),0,0,-y;
       -y*(s-x),0,0,-y;
       -2*y^2,y*(s-x),y*(-r-s-x),-a*y] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gram, Matrix.mul_apply, Fin.sum_univ_four, transpose_apply] <;> simp [J, CQ] <;> ring!

def quartic (a b r s : K) : K[X] :=
  X^4 - C (2*a)*X^3 + C (a^2-6*r)*X^2 + C (2*a*r-4*b)*X + C ((r+2*s)^2)

theorem char_B0 (a b r s : K) : (gram (B0 a b r s)).charpoly = quartic a b r s := by
  rw [gram_B0, charpoly, det_succ_row_zero, Fin.sum_univ_four]
  simp [det_fin_three, Fin.succAbove, Fin.ext_iff, quartic, Polynomial.C_ofNat]
  ring


theorem char_CQ (a b r s x y : K) (h : curve a b r s x y) :
    (gram (CQ a r s x y)).charpoly =
      quartic (-y*a) ((-y)^3*b) ((-y)^2*r) ((-y)^2*s) := by
  rw [gram_CQ, charpoly, det_succ_row_zero, Fin.sum_univ_four]
  simp [det_fin_three, Fin.succAbove, Fin.ext_iff, quartic, Polynomial.C_ofNat]
  unfold curve at h
  have hp := congrArg (C : K →+* K[X]) h
  simp only [map_pow, map_mul, map_sub, map_neg, map_add] at hp
  linear_combination -4 * C y ^ 2 * X * hp

section
variable {F : Type} [Field F] [CharZero F]

theorem recover_quartic (a b r s : F) :
    recover (r+2*s) (quartic a b r s) = (a,b,r,s) := by
  simp only [recover, quartic, coeff_add, coeff_sub, coeff_C, coeff_X_pow, coeff_C_mul_X_pow,
    coeff_C_mul_X]
  norm_num

theorem label_B0 (a b r s : F) :
    label (B0 a b r s) = (a,b,r,s) := by
  rw [label, char_B0, det_B0, recover_quartic]

theorem label_CQ (a b r s x y : F) (h : curve a b r s x y) :
    label (CQ a r s x y) = dilate (-y) (a,b,r,s) := by
  rw [label, char_CQ a b r s x y h, det_CQ,
    show (-y)^2*(r+2*s) = (-y)^2*r + 2*((-y)^2*s) by ring, recover_quartic]
  rfl

end
end TwoMarked.Orbit
