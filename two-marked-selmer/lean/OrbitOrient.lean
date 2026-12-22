import OrbitRationalRoot

/-! Permuting the first pair reverses the oriented determinant.
Interchanging the two pairs preserves all four parameters. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
open QuarticGap

variable {K : Type} [Field K] [CharZero K] {B : Mat K} {a b r s : K}

theorem label_transpose (B : Mat K) : label Bᵀ = label B := by
  rw [same_label_iff]
  refine ⟨det_transpose B, ?_⟩
  simp only [gram,transpose_transpose]
  rw [Matrix.mul_assoc (J*B), Matrix.mul_assoc (J*Bᵀ), charpoly_mul_comm]

omit [CharZero K] in
theorem swapPair_det (B : Mat K) : (swapPair B).det = -B.det := by
  let S : Mat K := !![1,0,0,0;0,0,1,0;0,1,0,0;0,0,0,1]
  have hs : swapPair B = S * B := by
    ext i j
    fin_cases i <;> simp [swapPair,S,Matrix.mul_apply,Fin.sum_univ_four]
  have hd : S.det = -1 := by
    rw [det_succ_row_zero,Fin.sum_univ_four]
    simp [S,det_fin_three,Fin.succAbove,Fin.ext_iff]
  rw [hs,det_mul,hd,neg_one_mul]

omit [CharZero K] in
theorem swapPair_gram (B : Mat K) : gram (swapPair B) = gram B := by
  have hn : (swapPair B)ᵀ * J * swapPair B = Bᵀ * J * B := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply]
    simp [swapPair,J]
    ring
  simp only [gram, Matrix.mul_assoc] at hn ⊢
  exact congrArg (J * ·) hn

theorem label_swapPair (hl : label B = (a,b,r,s)) :
    label (swapPair B) = (a,b,r,-r-s) := by
  obtain ⟨hd,hc⟩ := fiber_eq.mp hl
  apply fiber_eq.mpr
  rw [swapPair_det,hd,swapPair_gram,hc]
  constructor
  · ring
  simp only [quartic,show (r+2*(-r-s))^2 = (r+2*s)^2 by ring]

def lastMark (i : Fin 4) (r s : K) : K := ![s,-r-s,s,-r-s] i

theorem label_orient (hl : label B = (a,b,r,s)) (i : Fin 4) :
    label (QuarticGap.orient B i) = (a,b,r,lastMark i r s) := by
  fin_cases i
  · exact hl
  · exact label_swapPair hl
  · exact (label_transpose B).trans hl
  · exact label_swapPair ((label_transpose B).trans hl)

omit [CharZero K] in
theorem weier_orient (a b r s : K) (i : Fin 4) :
    weier a b r (lastMark i r s) = weier a b r s := by
  fin_cases i <;> ext <;> simp [weier,lastMark] <;> ring

omit [CharZero K] in
theorem lastMark_regular (hr : r + 2*s ≠ 0) (i : Fin 4) :
    r + 2*lastMark i r s ≠ 0 := by
  fin_cases i <;> simp [lastMark] <;> first | exact hr | intro h; apply hr; linear_combination -h

end TwoMarked.Orbit
