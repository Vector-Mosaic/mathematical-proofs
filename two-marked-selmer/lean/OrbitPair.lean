import OrbitMatch
import OrbitCompose

/-! Constructive factorization of a split four-dimensional special isometry.
Use its first column to reduce to the stabilizer of the upper-left matrix unit. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [Field K]

theorem special_pair {L R : Small K} (h : L.det * R.det = 1) : special (pair L R) := by
  simp [special,pair_sim,det_pair,h]

theorem special_mul {U V : Mat K} (hu : special U) (hv : special V) : special (U*V) := by
  refine ⟨?_,by rw [det_mul,hu.2,hv.2,one_mul]⟩
  rw [transpose_mul]
  calc
    _ = Vᵀ * (Uᵀ * J * U) * V := by simp only [Matrix.mul_assoc]
    _ = J := by rw [hu.1,hv.1]

theorem columns {U : Mat K} (h : special U) (i j : Fin 4) :
    U 0 i * U 3 j - U 1 i * U 2 j - U 2 i * U 1 j + U 3 i * U 0 j = J i j := by
  rw [← h.1]
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_four]
  simp [J]
  ring

theorem external_product {a b c d : K} (h : a*d = b*c) :
    ∃ x y z w : K, a = x*z ∧ b = x*w ∧ c = y*z ∧ d = y*w := by
  by_cases ha : a = 0
  · rw [ha,zero_mul] at h
    rcases mul_eq_zero.mp h.symm with hb|hc
    · exact ⟨0,1,c,d,by simp [ha,hb]⟩
    exact ⟨b,d,0,1,by simp [ha,hc]⟩
  refine ⟨1,c/a,a,b,(one_mul _).symm,(one_mul _).symm,(div_mul_cancel₀ _ ha).symm,?_⟩
  field_simp
  linear_combination h

theorem first_col {x y : K} (h : x = 0 → y ≠ 0) :
    ∃ L : Small K, L.det = 1 ∧ L 0 0 = x ∧ L 1 0 = y := by
  by_cases hx : x = 0
  · refine ⟨!![x,-y⁻¹; y,0],?_,rfl,rfl⟩
    simp [det_fin_two,h hx]
  exact ⟨!![x,0; y,x⁻¹], by simp [det_fin_two,hx],rfl,rfl⟩

variable [CharZero K]

theorem first_match {U : Mat K} (h : special U) :
    ∃ L R : Small K, L.det = 1 ∧ R.det = 1 ∧ ∀ i, U i 0 = pair L R i 0 := by
  have h0 := columns h 0 0
  have h3 := columns h 0 3
  simp [J] at h0 h3
  have h1 : U 0 0 * U 3 0 = U 1 0 * U 2 0 := by linear_combination h0 / 2
  obtain ⟨x,y,z,w,ha,hb,hc,hd⟩ := external_product h1
  rw [ha,hb,hc,hd] at h3
  obtain ⟨L,hl,l0,l1⟩ := first_col (x := x) (y := y) (by
    intro hx hy
    simp [hx,hy] at h3)
  obtain ⟨R,hr,r0,r1⟩ := first_col (x := z) (y := w) (by
    intro hz hw
    simp [hz,hw] at h3)
  refine ⟨L,R,hl,hr,?_⟩
  intro i
  fin_cases i <;> simp [pair,hi,lo,l0,l1,r0,r1,ha,hb,hc,hd]

omit [CharZero K] in
theorem last_row {U : Mat K} (h : special U) (h0 : ∀ i, U i 0 = (1 : Mat K) i 0) :
    U 3 1 = 0 ∧ U 3 2 = 0 ∧ U 3 3 = 1 := by
  have h1 := columns h 0 1
  have h2 := columns h 0 2
  have h3 := columns h 0 3
  simp [J,h0] at h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem middle_det {U : Mat K} (h : special U) (h0 : ∀ i, U i 0 = (1 : Mat K) i 0) :
    U 1 1 * U 2 2 = 1 := by
  obtain ⟨h31,h32,h33⟩ := last_row h h0
  have hd := h.2
  rw [det_succ_column_zero,Fin.sum_univ_four] at hd
  simp [h0,h31,h32,h33,det_fin_three,Fin.succAbove,Fin.ext_iff] at hd
  have h12 := columns h 1 2
  simp [h31,h32,J] at h12
  linear_combination (hd - h12) / 2

set_option maxHeartbeats 2000000 in
theorem fixed_pair {U : Mat K} (h : special U) (h0 : ∀ i, U i 0 = (1 : Mat K) i 0) :
    ∃ L R : Small K, L.det * R.det = 1 ∧ U = pair L R := by
  obtain ⟨h31,h32,h33⟩ := last_row h h0
  have h12 := middle_det h h0
  have hn : U 1 1 ≠ 0 := left_ne_zero_of_mul_eq_one h12
  have hm : U 2 2 ≠ 0 := right_ne_zero_of_mul_eq_one h12
  have h11 := columns h 1 1
  have h22 := columns h 2 2
  simp [h31,h32,J] at h11 h22
  have hc : U 2 1 = 0 := mul_left_cancel₀ hn (by linear_combination -h11 / 2)
  have hb : U 1 2 = 0 := mul_left_cancel₀ hm (by linear_combination -h22 / 2)
  have h13 := columns h 1 3
  have h23 := columns h 2 3
  have h3 := columns h 3 3
  simp [h31,h32,h33,hc,hb,J] at h13 h23 h3
  have hd : U 1 3 = U 0 2 * U 1 1 := by
    linear_combination -U 1 3 * h12 - U 1 1 * h23
  have he : U 2 3 = U 2 2 * U 0 1 := by
    linear_combination -U 2 3 * h12 - U 2 2 * h13
  have hf : U 0 3 = U 0 2 * U 0 1 := by
    linear_combination h3 / 2 - U 0 1 * h23 + U 1 3 * he
  refine ⟨!![1,U 0 2;0,U 2 2],!![1,U 0 1;0,U 1 1],?_,?_⟩
  · simp [det_fin_two,mul_comm,h12]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pair,hi,lo,h0,h31,h32,h33,hb,hc,hf,hd,he,h12,mul_comm]

theorem pair_of_special {U : Mat K} (h : special U) :
    ∃ L R : Small K, L.det * R.det = 1 ∧ U = pair L R := by
  obtain ⟨A,C,ha,hc,hcol⟩ := first_match h
  have hp := special_pair (L := A) (R := C) (by rw [ha,hc,one_mul])
  have hu := special_unit hp
  obtain ⟨B,D,hd,he⟩ := fixed_pair (special_mul (special_inv hp) h) (by
    intro i
    simpa only [Matrix.mul_apply,hcol] using
      congrArg (fun M : Mat K => M i 0) (Matrix.nonsing_inv_mul _ hu))
  refine ⟨A*B,C*D,?_,?_⟩
  · simp [det_mul,ha,hc,hd]
  rw [pair_mul,← he,Matrix.mul_nonsing_inv_cancel_left _ _ hu]

end TwoMarked.Orbit
