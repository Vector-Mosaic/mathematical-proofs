import OrbitLift

/-! The two remaining charts when a marked point is a point of order two. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
variable {K : Type} [Field K]

def swapMat (x : K) : Small K := !![0,1;-x,0]
def markMat (a x : K) : Small K := !![-x,0;-x*a,x]

theorem det_swap (x : K) : (swapMat x).det = x := by simp [swapMat,det_fin_two]
theorem det_mark (a x : K) : (markMat a x).det = -x^2 := by
  simp [markMat,det_fin_two,sq]

set_option maxHeartbeats 2000000 in
theorem s_shift (a r s : K) (hc : derivAt a r s s 0 ≠ 0) :
    ∃ g : G K, shiftAt (B0 a (-2*0-a*s) r s) s (derivAt a r s s 0) g := by
  let d := s-(-r-s)
  have he : derivAt a r s s 0 = (s-r)*d := by unfold d derivAt; ring
  rw [he] at hc ⊢
  have hn := left_ne_zero_of_mul hc
  have hd := right_ne_zero_of_mul hc
  apply lift_shift (A := swapMat d) (C := markMat a d) (D := swapMat (s-r))
  · rw [pair_formula,pair_formula]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_four,xMatrix,swapMat,markMat,B0,d] <;> ring
  · rw [det_xMatrix,det_swap,det_mark,det_swap]
    ring
  · rw [det_mark,det_swap]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd)) hn
  · simp [markMat]
  · simp [swapMat]

set_option maxHeartbeats 2000000 in
theorem h_shift (a r s : K) (hc : derivAt a r s (-r-s) 0 ≠ 0) :
    ∃ g : G K, shiftAt (B0 a (-2*0-a*(-r-s)) r s) (-r-s) (derivAt a r s (-r-s) 0) g := by
  let d := (-r-s)-s
  have he : derivAt a r s (-r-s) 0 = ((-r-s)-r)*d := by unfold d derivAt; ring
  rw [he] at hc ⊢
  have hn := left_ne_zero_of_mul hc
  have hd := right_ne_zero_of_mul hc
  apply lift_shift (A := swapMat d) (C := swapMat ((-r-s)-r)) (D := markMat a d)
  · rw [pair_formula,pair_formula]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_four,xMatrix,swapMat,markMat,B0,d] <;> ring_nf
    simp
  · rw [det_xMatrix,det_swap,det_mark,det_swap]
    ring
  · rw [det_mark,det_swap]
    exact mul_ne_zero hn (neg_ne_zero.mpr (pow_ne_zero _ hd))
  · simp [swapMat]
  · simp [markMat]

end TwoMarked.Orbit
