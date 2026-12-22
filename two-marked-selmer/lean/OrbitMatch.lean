import OrbitEigen

/-! Match orthogonal eigenframes while keeping track of determinant signs. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [Field K]

theorem special_unit {U : Mat K} (h : special U) : IsUnit U.det := by
  rw [h.2]; exact isUnit_one

theorem match_special {V W : Mat K} (hv : IsUnit V.det)
    (hd : V.det = W.det) (h : Vᵀ * J * V = Wᵀ * J * W) :
    special (W * V⁻¹) := by
  constructor
  · rw [transpose_mul]
    calc
      _ = V⁻¹ᵀ * (Wᵀ * J * W) * V⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (V * V⁻¹)ᵀ * J * (V * V⁻¹) := by
        rw [← h, transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv V hv, transpose_one, one_mul, mul_one]
  · rw [det_mul, ← hd, ← det_mul, Matrix.mul_nonsing_inv V hv, det_one]

theorem special_inv {U : Mat K} (h : special U) : special U⁻¹ := by
  simpa using match_special (W := 1) (special_unit h)
    (by rw [h.2, det_one]) (by simp [h.1])

theorem special_transpose {U : Mat K} (h : special U) : special Uᵀ := by
  have h₁ : Uᵀ = J * U⁻¹ * J := by
    have hh := congrArg (fun M : Mat K => M * U⁻¹ * J) h.1
    simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ (special_unit h), Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (special_unit h), Matrix.one_mul, J_sq, Matrix.mul_one] using hh
  refine ⟨?_,by rw [det_transpose,h.2]⟩
  rw [transpose_transpose, h₁]
  calc
    _ = U * (J * J) * U⁻¹ * J := by simp only [Matrix.mul_assoc]
    _ = J := by rw [J_sq,mul_one,Matrix.mul_nonsing_inv U (special_unit h),one_mul]

theorem special_eigenchange {V W A D : Mat K} {e : Fin 4 → K}
    (hv : Vᵀ * J * V = 1) (hv1 : V.det = 1) (he : A * V = V * diagonal e)
    (hw : Wᵀ * J * W = 1) (hw1 : W.det = 1) (hf : D * W = W * diagonal e) :
    ∃ U : Mat K, special U ∧ U * A = D * U := by
  have hvu : IsUnit V.det := hv1.symm ▸ isUnit_one
  refine ⟨W*V⁻¹,match_special hvu (hv1.trans hw1.symm) (hv.trans hw.symm),?_⟩
  apply ((Matrix.isUnit_iff_isUnit_det V).mpr hvu).mul_right_cancel
  rw [Matrix.mul_assoc _ A, he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right V W hvu,
    Matrix.mul_assoc D, Matrix.nonsing_inv_mul_cancel_right V W hvu, hf]

theorem special_left {B D U : Mat K} (hu : special U) (hb : IsUnit B.det)
    (hd : B.det = D.det) (he : U * gram B = gram D * U) :
    ∃ L : Mat K, special L ∧ L * B = D * U := by
  refine ⟨D * U * B⁻¹, match_special hb (by rw [det_mul,hu.2,mul_one,hd]) ?_,
    Matrix.nonsing_inv_mul_cancel_right _ _ hb⟩
  rw [transpose_mul]
  calc
    _ = Uᵀ * J * U * gram B := by rw [hu.1, J_gram]
    _ = Uᵀ * J * (gram D * U) := by rw [Matrix.mul_assoc _ U, he]
    _ = Uᵀ * (Dᵀ * J * D) * U := by rw [← J_gram]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Equality of labels in a regular fibre induces actual oriented
orthogonal transformations on both sides of the matrix. -/
theorem geometric_match [CharZero K] [IsAlgClosed K] {B D : Mat K}
    (hl : label B = label D) (hb : B.det ≠ 0) (hs : (gram B).charpoly.Separable) :
    ∃ L R : Mat K, special L ∧ special R ∧ L * B * Rᵀ = D := by
  obtain ⟨hd,hp⟩ := (same_label_iff B D).mp hl
  obtain ⟨e,hi,hr⟩ := root_order (gram B) hs
  obtain ⟨V,hv,hv1,he⟩ := normalized_frame B e hi hr
  obtain ⟨W,hw,hw1,hf⟩ := normalized_frame D e hi (by rw [← hp]; exact hr)
  obtain ⟨U,hu,hg⟩ := special_eigenchange hv hv1 he hw hw1 hf
  obtain ⟨L,hL,hb'⟩ := special_left hu (isUnit_iff_ne_zero.mpr hb) hd hg
  refine ⟨L,U⁻¹ᵀ,hL,special_transpose (special_inv hu),?_⟩
  rw [hb',transpose_transpose,Matrix.mul_nonsing_inv_cancel_right _ _ (special_unit hu)]

end TwoMarked.Orbit
