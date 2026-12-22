import QuarticGapLine

/-! # Projective factorization at a centered nodal prime -/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit Glue NodalLift
variable {p : ℕ} [Fact p.Prime]

lemma primitive_scale {m : Orbit.Small ℚ_[p]} (hm : m.det ≠ 0) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ (∀ i j, ‖(u • m) i j‖ ≤ 1) ∧ (∃ i j, ‖(u • m) i j‖ = 1) := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun z : Fin 2 × Fin 2 => ‖m z.1 z.2‖) Finset.univ_nonempty
  have hmax (a b : Fin 2) : ‖m a b‖ ≤ ‖m z.1 z.2‖ := hz (a,b) (Finset.mem_univ _)
  have h₀ : m z.1 z.2 ≠ 0 := by
    intro he
    have hzero (i j) : m i j = 0 := norm_le_zero_iff.mp (by simpa [he] using hmax i j)
    simp [Matrix.det_fin_two,hzero] at hm
  refine ⟨(m z.1 z.2)⁻¹,inv_ne_zero h₀,fun i j => ?_,z.1,z.2,?_⟩
  · rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv,inv_mul_le_iff₀
      (norm_pos_iff.mpr h₀),mul_one]
    exact hmax i j
  · rw [Matrix.smul_apply,smul_eq_mul,inv_mul_cancel₀ h₀,norm_one]

lemma unit_diag_factor {m : Orbit.Small ℚ_[p]} {t : ℚ_[p]} (ht : t ≠ 0)
    (hmax : ∀ i j, ‖m i j‖ ≤ 1) (hline : ∀ i, ‖m i 1‖ ≤ ‖t‖)
    (hdet : ‖m.det‖ = ‖t‖) : ∃ U : Orbit.Small ℚ_[p], LocalUnit U ∧ U * diag t = m := by
  let U : Orbit.Small ℚ_[p] := !![m 0 0, m 0 1 / t; m 1 0, m 1 1 / t]
  have he : U * diag t = m := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U,diag,Matrix.mul_apply,Fin.sum_univ_two,div_mul_cancel₀ _ ht]
  have hu (i) : ‖m i 1 / t‖ ≤ 1 := by
    rw [norm_div,div_le_one (norm_pos_iff.mpr ht)]
    exact hline i
  refine ⟨U,⟨?_,?_⟩,he⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact hmax 0 0
    · exact hu 0
    · exact hmax 1 0
    · exact hu 1
  · rw [← he,Matrix.det_mul,norm_mul,show (diag t).det = t by simp [diag,Matrix.det_fin_two]] at hdet
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr ht) (hdet.trans (one_mul _).symm)

theorem Centered.factor {m : Orbit.Small ℚ_[p]} {f g : Q ℚ_[p]}
    (hf : Centered f) (h2 : ‖(2:ℚ_[p])‖ = 1) (hm : m.det ≠ 0)
    (hint : Integral f) (hg : Integral g) (h : Transforms m f g) :
    ∃ u t : ℚ_[p], u ≠ 0 ∧ t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ ‖disc f‖ ≤ ‖t‖^2 ∧
    ∀ z : ℚ_[p], ‖z‖ = ‖t‖ → ∃ U : Orbit.Small ℚ_[p], LocalUnit U ∧ U * diag z = u • m := by
  obtain ⟨u,hu,hmax,hone⟩ := primitive_scale hm
  let n := u • m
  have hn : n.det ≠ 0 := by
    unfold n; rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hu) hm
  have hd : ‖n.det‖ ≤ 1 := by
    rw [Matrix.det_fin_two]
    exact LocalLift.sub_le (LocalLift.mul_le (hmax _ _) (hmax _ _))
      (LocalLift.mul_le (hmax _ _) (hmax _ _))
  have hl := hf.line h2 hn hint hg (h.scalar u) hmax hone
  obtain ⟨i,j,hij⟩ := hone
  have hgap := gap hn hint hg (h.scalar u) i j
  change ‖n i j‖ = 1 at hij
  rw [hij,one_pow,mul_one] at hgap
  refine ⟨u,n.det,hu,hn,hd,hgap,fun z hz => ?_⟩
  have hzne : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact norm_pos_iff.mpr hn)
  exact unit_diag_factor hzne hmax (fun k => (hl k).trans_eq hz.symm) hz.symm

end TwoMarked.QuarticGap
