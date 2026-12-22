import Orbit

open Matrix hiding J
open Polynomial
noncomputable section
namespace TwoMarked.Orbit

section Ring
variable {K : Type} [CommRing K]

theorem J_transpose : (J : Mat K)ᵀ = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem J_sq : (J : Mat K) * J = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, J]

theorem det_J : (J : Mat K).det = 1 := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp [det_fin_three, J, Fin.succAbove, Fin.ext_iff]
  ring

theorem det_gram (B : Mat K) : (gram B).det = B.det ^ 2 := by
  simp [gram, det_mul, det_J, det_transpose, sq]

theorem J_gram (B : Mat K) : J * gram B = Bᵀ * J * B := by
  simp only [gram, ← Matrix.mul_assoc, J_sq, Matrix.one_mul]

theorem gram_symm (B : Mat K) : (gram B)ᵀ * J = J * gram B := by
  rw [J_gram]
  simpa only [transpose_mul, transpose_transpose, J_transpose, Matrix.mul_assoc] using
    congrArg Matrix.transpose (J_gram B)

end Ring

variable {K : Type} [Field K] [CharZero K]

theorem det_of_label {B : Mat K} {a b r s : K} (h : label B = (a,b,r,s)) :
    B.det = r+2*s := by
  simp only [label, recover, Prod.mk.injEq] at h
  obtain ⟨_, _, hr, hs⟩ := h
  rw [← hr, ← hs]
  ring

/-- Equality of labels is exactly equality of all five coefficients
and the oriented determinant, without a smoothness hypothesis. -/
theorem same_label_iff (B D : Mat K) :
    label B = label D ↔ B.det = D.det ∧ (gram B).charpoly = (gram D).charpoly := by
  constructor
  · intro h
    simp only [label, recover, Prod.mk.injEq] at h
    obtain ⟨ha,hb,hr,hs⟩ := h
    have e₃ : (gram B).charpoly.coeff 3 = (gram D).charpoly.coeff 3 := by
      linear_combination -2 * ha
    rw [ha] at hr
    have e₂ : (gram B).charpoly.coeff 2 = (gram D).charpoly.coeff 2 := by
      linear_combination -6 * hr
    rw [ha, e₂] at hb hs
    have e₁ : (gram B).charpoly.coeff 1 = (gram D).charpoly.coeff 1 := by
      linear_combination -4 * hb
    have ed : B.det = D.det := by linear_combination 2 * hs
    refine ⟨ed,?_⟩
    have h₀ (M : Mat K) : M.det^2 = (gram M).charpoly.coeff 0 := by
      simpa [det_gram, show (-1 : K)^4 = 1 by ring] using Matrix.det_eq_sign_charpoly_coeff (gram M)
    have h₄ (M : Mat K) : M.charpoly.coeff 4 = 1 := by
      simpa using M.charpoly_monic.coeff_natDegree
    ext i
    by_cases hi : 4 < i
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi :
              (gram B).charpoly.natDegree < i),
          coeff_eq_zero_of_natDegree_lt (by simpa using hi :
              (gram D).charpoly.natDegree < i)]
    · interval_cases i
      · rw [← h₀, ← h₀, ed]
      · exact e₁
      · exact e₂
      · exact e₃
      · rw [h₄, h₄]
  · rintro ⟨hd,hp⟩
    rw [label, label, hd, hp]

theorem fiber_eq {B : Mat K} {a b r s : K} :
    label B = (a,b,r,s) ↔ B.det = r+2*s ∧ (gram B).charpoly = quartic a b r s := by
  rw [← label_B0 a b r s, same_label_iff, det_B0, char_B0]

end TwoMarked.Orbit
