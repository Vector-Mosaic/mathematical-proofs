import OrbitSigns

/-! All even sign changes occur, and only the simultaneous reversal
acts trivially. Normalize the sign on the first eigenline to be positive. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit
variable {K : Type} [Field K]

theorem raw_signs [IsAlgClosed K] {B V : Mat K} {e : Fin 4 → K}
    (hv : Vᵀ*J*V = 1) (hd : V.det = 1) (he : gram B * V = V * diagonal e)
    (hi : Function.Injective e) {g : G K} (hg : g • B = B) :
    ∃ s : Fin 4 → K, (∀ i, s i ^ 2 = 1) ∧ (∏ i, s i) = 1 ∧ signsAct B V s g := by
  obtain ⟨L,U,hl,hu,hh⟩ := special_repr g
  rw [hh] at hg
  have hL : L*B = B*U⁻¹ := by
    exact (Matrix.mul_nonsing_inv_cancel_right _ _ (special_unit hu)).symm.trans
      (congrArg (fun M : Mat K => M * U⁻¹) hg)
  obtain ⟨s,hs,ht,hU⟩ := diagonalize_commuting (special_inv hu)
    (intertwines hl (special_inv hu) hL) hv hd he hi
  refine ⟨s,hs,ht,signs_act_of_match hd (special_inv hu) ?_ hL hU hs⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ (special_unit hu)]
  exact hh

theorem frame_reweight {V : Mat K} {s : Fin 4 → K} (hv : Vᵀ*J*V = 1)
    (hd : V.det = 1) (hs : ∀ i, s i^2 = 1) (hp : ∏ i, s i = 1) :
    ∃ U : Mat K, special U ∧ U * V = V * diagonal s := by
  have hu : IsUnit V.det := hd.symm ▸ isUnit_one
  have hw : (V * diagonal s)ᵀ * J * (V * diagonal s) = 1 :=
    reweight (q := fun _ => 1) s (by simpa using hv) (by simpa using hs)
  refine ⟨V * diagonal s * V⁻¹,match_special hu ?_ (hv.trans hw.symm),
    Matrix.nonsing_inv_mul_cancel_right _ _ hu⟩
  rw [det_mul,det_diagonal,hp,mul_one]

theorem signs_occurs [CharZero K] {B V : Mat K} {e s : Fin 4 → K} (hb : B.det ≠ 0)
    (hv : Vᵀ*J*V = 1) (hd : V.det = 1) (he : gram B * V = V * diagonal e)
    (hs : ∀ i, s i^2 = 1) (hp : ∏ i, s i = 1) :
    ∃ g : G K, g • B = B ∧ signsAct B V s g := by
  have hvu : IsUnit V.det := hd.symm ▸ isUnit_one
  obtain ⟨U,hu,hU⟩ := frame_reweight hv hd hs hp
  have hc : U * gram B = gram B * U := by
    apply ((Matrix.isUnit_iff_isUnit_det V).mpr hvu).mul_right_cancel
    rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,hU,Matrix.mul_assoc _ U,hU,
      ← Matrix.mul_assoc _ V,he,Matrix.mul_assoc,Matrix.mul_assoc,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm (e _)]
  obtain ⟨L,hl,hL⟩ := special_left hu (isUnit_iff_ne_zero.mpr hb) rfl hc
  obtain ⟨g,hg⟩ := group_of_special hl (special_inv hu)
  refine ⟨g,?_,signs_act_of_match hd hu hg hL hU hs⟩
  rw [hg,hL,Matrix.mul_nonsing_inv_cancel_right _ _ (special_unit hu)]

def sign (K : Type) [Field K] (b : Bool) : K := if b then -1 else 1

def codes (K : Type) [Field K] (p : Bool × Bool) : Fin 4 → K :=
  ![1,sign K p.1,sign K p.2,sign K p.1 * sign K p.2]

theorem codes_valid (p : Bool × Bool) :
    (∀ i, codes K p i ^ 2 = 1) ∧ (∏ i, codes K p i) = 1 := by
  rcases p with ⟨a,b⟩
  constructor
  · intro i
    fin_cases i <;> cases a <;> cases b <;> simp [codes,sign]
  · cases a <;> cases b <;> simp [Fin.prod_univ_four,codes,sign]

theorem normalize_signs {s : Fin 4 → K} (hs : ∀ i, s i^2 = 1) (hp : ∏ i, s i = 1) :
    ∃ p : Bool × Bool, ∀ i, codes K p i = s 0 * s i := by
  have aux (i : Fin 4) : ∃ b, sign K b = s 0 * s i := by
    have h : (s 0 * s i)^2 = 1 := by rw [mul_pow,hs,hs,one_mul]
    rcases sq_eq_one_iff.mp h with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  obtain ⟨a,ha⟩ := aux 1
  obtain ⟨b,hb⟩ := aux 2
  have h₀ : s 0 * s 0 = 1 := by rw [← sq,hs]
  refine ⟨(a,b),?_⟩
  intro i
  fin_cases i
  · exact h₀.symm
  · exact ha
  · exact hb
  change sign K a * sign K b = s 0 * s 3
  rw [ha,hb]
  have hq : s 0 * s 1 * s 2 = s 3 := by
    rw [Fin.prod_univ_four] at hp
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hp)
      (hp.trans (by rw [← sq,hs]))
  rw [← hq]
  ring

theorem signs_codes {B V : Mat K} {g : G K} {s : Fin 4 → K}
    (hs : ∀ i, s i^2 = 1) (hp : ∏ i, s i = 1) (ha : signsAct B V s g) :
    ∃ p : Bool × Bool, signsAct B V (codes K p) g := by
  obtain ⟨p,h⟩ := normalize_signs hs hp
  refine ⟨p,fun X => ?_⟩
  rw [ha]
  congr 1
  ext i j
  rw [mul_diagonal,mul_diagonal,diagonal_mul,diagonal_mul,h,h]
  linear_combination -s i * X i j * s j * hs 0

end TwoMarked.Orbit
