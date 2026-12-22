import OrbitGeometric

/-! Stabilizer transformations in the eigenframe. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [Field K]

theorem special_scale {A C : Small K} {u : K} (h : u^2 * (A.det * C.det) = 1) :
    special (u • pair A C) := by
  constructor
  · simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pair_sim,
      ← mul_assoc u u, ← sq, h, one_smul]
  · rw [det_smul, Fintype.card_fin, det_pair, show (4 : ℕ) = 2 * 2 by rfl, pow_mul,
      ← mul_pow, h, one_pow]

/-- In the effective action one can represent all group elements by two
special isometries over the algebraic closure. -/
theorem special_repr [IsAlgClosed K] (g : G K) :
    ∃ L U : Mat K, special L ∧ special U ∧ ∀ X, g • X = L * X * U := by
  obtain ⟨f,rfl⟩ := project_surjective g
  let a := (f.val 0).det * (f.val 1).det
  let b := (f.val 2).det * (f.val 3).det
  have hp : a*b = 1 := f.property
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq b (n := 2) (by decide)
  have h₀ : u ≠ 0 := by
    intro h
    rw [← hu,h] at hp
    simp at hp
  refine ⟨u • pair (f.val 0) (f.val 1), (u⁻¹ • pair (f.val 2) (f.val 3))ᵀ, ?_, ?_, ?_⟩
  · exact special_scale (by rw [hu]; exact (mul_comm b a).trans hp)
  · apply special_transpose
    apply special_scale
    change u⁻¹ ^ 2 * b = 1
    rw [inv_pow, ← hu, inv_mul_cancel₀ (pow_ne_zero _ h₀)]
  · intro X
    rw [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ h₀, one_smul]
    rfl

theorem group_of_special [CharZero K] {L U : Mat K} (hl : special L) (hu : special U) :
    ∃ g : G K, ∀ X, g • X = L * X * U := by
  obtain ⟨A,B,h₁,rfl⟩ := pair_of_special hl
  obtain ⟨C,D,h₂,hd⟩ := pair_of_special (special_transpose hu)
  refine ⟨project ⟨![A,B,C,D], by simp [factor,h₁,h₂]⟩, ?_⟩
  intro X
  change pair A B * X * (pair C D)ᵀ = _
  rw [← hd,transpose_transpose]

theorem intertwines {L U B : Mat K} (hl : special L) (hu : special U)
    (he : L * B = B * U) : U * gram B = gram B * U := by
  have hj : J * Uᵀ * J = U⁻¹ := by
    apply ((Matrix.isUnit_iff_isUnit_det U).mpr (special_unit hu)).mul_right_cancel
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (special_unit hu),
      ← Matrix.mul_assoc Uᵀ,hu.1,J_sq]
  have hg : gram B = U⁻¹ * gram B * U := by
    rw [← hj]
    calc
      _ = J * ((L * B)ᵀ * J * (L * B)) := by
        rw [transpose_mul,show Bᵀ * Lᵀ * J * (L * B) = Bᵀ * (Lᵀ * J * L) * B by
              simp only [Matrix.mul_assoc],hl.1]
        simp only [gram,Matrix.mul_assoc]
      _ = J * Uᵀ * (J * gram B) * U := by
        rw [he,transpose_mul,J_gram]
        simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  nth_rw 1 [hg]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (special_unit hu),one_mul]

theorem diagonalize_commuting {U A V : Mat K} {e : Fin 4 → K}
    (hu : special U) (hc : U*A = A*U) (hv : Vᵀ*J*V = 1) (hd : V.det = 1)
    (he : A * V = V * diagonal e) (hi : Function.Injective e) :
    ∃ s : Fin 4 → K, (∀ i, s i ^ 2 = 1) ∧ (∏ i, s i) = 1 ∧ U * V = V * diagonal s := by
  have hvu : IsUnit V.det := hd.symm ▸ isUnit_one
  let M := V⁻¹ * (U * V)
  have hl : V * M = U * V := Matrix.mul_nonsing_inv_cancel_left _ _ hvu
  have hcomm : diagonal e * M = M * diagonal e := by
    apply ((Matrix.isUnit_iff_isUnit_det V).mpr hvu).mul_left_cancel
    rw [← Matrix.mul_assoc,← he,Matrix.mul_assoc,hl,← Matrix.mul_assoc,← hc,
      Matrix.mul_assoc,he,← Matrix.mul_assoc,← Matrix.mul_assoc V,hl]
  let s := fun i => M i i
  have hs : M = diagonal s := diag_of_commute hi hcomm
  rw [hs] at hl
  refine ⟨s,?_,?_,hl.symm⟩
  · have hn : (V * diagonal s)ᵀ * J * (V * diagonal s) = 1 := by
      rw [hl,transpose_mul]
      calc
        _ = Vᵀ * (Uᵀ * J * U) * V := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hu.1,hv]
    rw [transpose_mul,diagonal_transpose,show diagonal s * Vᵀ * J * (V*diagonal s) =
       diagonal s * (Vᵀ * J * V) * diagonal s by simp only [Matrix.mul_assoc],hv,
      mul_one,diagonal_mul_diagonal] at hn
    intro i
    simpa only [diagonal_apply_eq,one_apply_eq,sq] using
      congrArg (fun N : Mat K => N i i) hn
  · have hh := congrArg Matrix.det hl
    simpa [det_mul,hd,hu.2,det_diagonal] using hh

/-- Transport transformed arrays back and forth through a fixed eigenframe. -/
def inFrame (B V X : Mat K) : Mat K := B * V * X * V⁻¹

def signsAct (B V : Mat K) (s : Fin 4 → K) (g : G K) : Prop :=
  ∀ X, g • inFrame B V X = inFrame B V (diagonal s * X * diagonal s)

theorem signs_act_of_match {L U B V : Mat K} {s : Fin 4 → K} {g : G K}
    (hv : V.det = 1) (hu : special U) (hg : ∀ X, g • X = L * X * U⁻¹)
    (hl : L * B = B * U) (he : U*V = V * diagonal s) (hs : ∀ i, s i^2 = 1) :
    signsAct B V s g := by
  have hvu : IsUnit V.det := hv.symm ▸ isUnit_one
  have h₁ : V⁻¹ * U⁻¹ = diagonal s * V⁻¹ := by
    apply ((Matrix.isUnit_iff_isUnit_det U).mpr (special_unit hu)).mul_right_cancel
    rw [Matrix.nonsing_inv_mul_cancel_right _ _ (special_unit hu)]
    apply ((Matrix.isUnit_iff_isUnit_det V).mpr hvu).mul_right_cancel
    rw [Matrix.nonsing_inv_mul _ hvu,Matrix.mul_assoc _ U,he,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_right _ _ hvu,diagonal_mul_diagonal]
    simp only [← sq,hs,diagonal_one]
  intro X
  rw [hg,inFrame,inFrame,Matrix.mul_assoc L _ U⁻¹,Matrix.mul_assoc _ V⁻¹,h₁]
  simp only [← Matrix.mul_assoc,hl]
  rw [Matrix.mul_assoc B U V,he]
  simp only [Matrix.mul_assoc]

end TwoMarked.Orbit
