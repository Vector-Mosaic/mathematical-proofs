import GlueLocal
import GlueIntegral

/-! # Gluing the rows of a two-by-two matrix

Choose a first-column entry of maximal norm. The two diagonal norms of
an upper triangular row basis are then determined by this entry and the
determinant. The remaining freedom is one shear modulo the integers.
-/

open Matrix TwoMarked.Orbit
noncomputable section
namespace TwoMarked.Glue

def triangle {F : Type} [CommRing F] (a d z : F) : Orbit.Small F :=
  !![a,z*d;0,d]

theorem det_triangle {F : Type} [CommRing F] (a d z : F) : (triangle a d z).det = a*d := by
  simp [triangle, det_fin_two]

theorem map_triangle {F L : Type} [CommRing F] [CommRing L] (f : F →+* L) (a d z : F) :
    f.mapMatrix (triangle a d z) = triangle (f a) (f d) (f z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [triangle]

section Local
variable {p : ℕ} [Fact p.Prime]

def pivot (m : Orbit.Small ℚ_[p]) : ℚ_[p] :=
  if ‖m 0 0‖ < ‖m 1 0‖ then m 1 0 else m 0 0

theorem pivot_norm (m : Orbit.Small ℚ_[p]) :
    ‖pivot m‖ = max ‖m 0 0‖ ‖m 1 0‖ := by
  unfold pivot
  split
  · exact (max_eq_right (by linarith)).symm
  · exact (max_eq_left (by linarith)).symm

theorem pivot_ne {m : Orbit.Small ℚ_[p]} (hm : m.det ≠ 0) : pivot m ≠ 0 := by
  intro h
  have he := pivot_norm m
  rw [h,norm_zero] at he
  have h0 := norm_le_zero_iff.mp ((le_max_left _ _).trans he.ge)
  have h1 := norm_le_zero_iff.mp ((le_max_right _ _).trans he.ge)
  exact hm (by simp [det_fin_two, h0, h1])

theorem triangle_unit {a d z : ℚ_[p]} (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) (hz : ‖z‖ ≤ 1) :
    LocalUnit (triangle a d z) := by
  refine ⟨fun i j => ?_, by rw [det_triangle, norm_mul, ha, hd, one_mul]⟩
  fin_cases i <;> fin_cases j <;> simp [triangle, norm_mul, ha, hd, hz]

theorem shear (a d w z : ℚ_[p]) (h : ‖z - w‖ ≤ 1) :
    ∃ m : Orbit.Small ℚ_[p], LocalUnit m ∧ m * triangle a d w = triangle a d z := by
  refine ⟨triangle 1 1 (z-w), triangle_unit norm_one norm_one h, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, triangle]
  ring

theorem first_row {m : Orbit.Small ℚ_[p]} {a : ℚ_[p]} (hm : m.det ≠ 0) (ha : ‖a‖ = ‖pivot m‖) :
    ∃ b c, ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1 ∧ b*m 0 0 + c*m 1 0 = a := by
  have h : ‖a / pivot m‖ = 1 := by rw [norm_div, ha, div_self (norm_ne_zero_iff.mpr (pivot_ne hm))]
  have he := div_mul_cancel₀ a (pivot_ne hm)
  unfold pivot at h he
  split at h <;> rename_i heq
  · rw [ite_eq_left heq] at he
    exact ⟨0,_,by simp,h.le,by rw [zero_mul,zero_add,he]⟩
  · rw [ite_eq_right heq] at he
    exact ⟨_,0,h.le,by simp,by rw [zero_mul,add_zero,he]⟩

theorem normalize {m : Orbit.Small ℚ_[p]} {a d : ℚ_[p]} (hm : m.det ≠ 0)
    (ha : ‖a‖ = ‖pivot m‖) (hd : ‖a*d‖ = ‖m.det‖) :
    ∃ w, ∀ z : ℚ_[p], ‖z - w‖ ≤ 1 → LocalUnit (triangle a d z * m⁻¹) := by
  have hd0 : d ≠ 0 := by
    intro h
    exact norm_ne_zero_iff.mpr hm (by simpa [h] using hd.symm)
  obtain ⟨b,c,hb,hc,he⟩ := first_row hm ha
  let B : Orbit.Small ℚ_[p] :=
    !![b,c;-(d*m 1 0/m.det),d*m 0 0/m.det]
  let w := (b*m 0 1+c*m 1 1)/d
  have heq : B * m = triangle a d w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, triangle,
      B,w,he,div_mul_cancel₀ _ hd0]
    · field_simp
      ring
    · field_simp
      rw [det_fin_two]
      ring
  have hnorm : ∀ i : Fin 2, ‖d*m i 0/m.det‖ ≤ 1 := by
    intro i
    rw [norm_div, div_le_one (norm_pos_iff.mpr hm), ← hd, norm_mul, norm_mul, mul_comm ‖a‖,
      ha,pivot_norm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hu : LocalUnit B := by
    refine ⟨fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [B,hb,hc,-norm_div,hnorm]
    · have h := congrArg (fun x : Orbit.Small ℚ_[p] => ‖x.det‖) heq
      change ‖(B*m).det‖ = ‖(triangle a d w).det‖ at h
      rw [det_mul, norm_mul, det_triangle, hd] at h
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hm) (h.trans (one_mul _).symm)
  refine ⟨w,fun z hz => ?_⟩
  obtain ⟨v,hv,ev⟩ := shear a d w z hz
  rw [← ev, ← heq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hm.isUnit,
    Matrix.mul_one]
  exact hv.mul hu

end Local
end TwoMarked.Glue
