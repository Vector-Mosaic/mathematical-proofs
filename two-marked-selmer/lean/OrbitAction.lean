import OrbitBasic

/-! The hypercube action on the labels, including singular transformations. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [CommRing K]

theorem det_pair (L R : Small K) : (pair L R).det = (L.det * R.det)^2 := by
  have h : pair L R = reindex coord coord (kroneckerMap (· * ·) L R) := rfl
  rw [h, det_reindex_self, det_kronecker]
  simp [mul_pow]

set_option maxHeartbeats 3000000 in
theorem pair_sim (L R : Small K) :
    (pair L R)ᵀ * J * pair L R = (L.det * R.det) • J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, det_fin_two, J, pair, hi, lo] <;> ring!

theorem det_transform (g : Fin 4 → Small K) (B : Mat K) :
    (transform g B).det = factor g ^ 2 * B.det := by
  simp only [transform, det_mul, det_transpose, det_pair, factor]
  ring

/-- Moving the right matrix around the characteristic determinant gets rid of
both similitudes. No inverse or regularity hypothesis is necessary. -/
theorem gram_transport {L R : Mat K} {a b : K}
    (hl : Lᵀ * J * L = a • J) (hr : Rᵀ * J * R = b • J) (B : Mat K) :
    (gram (L * B * Rᵀ)).charpoly = ((a * b) • gram B).charpoly := by
  have h : gram (L * B * Rᵀ) = (a • (J * R * Bᵀ * J * B)) * Rᵀ := by
    unfold gram
    simp only [transpose_mul, transpose_transpose]
    calc
      _ = J * R * Bᵀ * (Lᵀ * J * L) * B * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hl, Matrix.mul_smul, Matrix.smul_mul]
  rw [h, charpoly_mul_comm, Matrix.mul_smul]
  have h' : Rᵀ * (J * R * Bᵀ * J * B) = (Rᵀ * J * R) * Bᵀ * J * B := by
    simp only [Matrix.mul_assoc]
  rw [h', hr]
  simp only [gram, Matrix.smul_mul, smul_smul]

theorem gram_transform (g : Fin 4 → Small K) (B : Mat K) :
    (gram (transform g B)).charpoly = (factor g • gram B).charpoly :=
  gram_transport (pair_sim (g 0) (g 1)) (pair_sim (g 2) (g 3)) B

theorem char_coeff_smul (B : Mat K) (c : K) (k : ℕ) (hk : k ≤ 4) :
    (c • B).charpoly.coeff (4 - k) = c ^ k * B.charpoly.coeff (4 - k) := by
  have hk' : k ≤ Fintype.card (Fin 4) := by simpa using hk
  have hm (M : Mat K) := Matrix.charpoly_coeff_eq_sum_minors M k hk'
  simp only [Fintype.card_fin] at hm
  rw [hm, hm, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  change (c • B.submatrix (Subtype.val : s → Fin 4) (Subtype.val : s → Fin 4)).det = _
  rw [det_smul, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]

section Field
variable {F : Type} [Field F]

theorem label_transform (g : Fin 4 → Small F) (B : Mat F) :
    label (transform g B) = dilate (factor g) (label B) := by
  have h := char_coeff_smul (gram B) (factor g)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  norm_num at h₁ h₂ h₃
  simp only [label, gram_transform, det_transform, recover, dilate, h₁, h₂, h₃]
  ext <;> ring

theorem label_invariant {g : Fin 4 → Small F} (h : factor g = 1) (B : Mat F) :
    label (transform g B) = label B := by
  simp [label_transform, h, dilate]

end Field
end TwoMarked.Orbit
