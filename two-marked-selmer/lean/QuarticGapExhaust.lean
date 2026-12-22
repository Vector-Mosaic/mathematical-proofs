import QuarticGapPairs

/-! # Exhaustion by the simultaneous diagonal moves and uniqueness of the gap -/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit Glue NodalLift
variable {p : ℕ} [Fact p.Prime]

lemma move_projective (z : ℚ_[p]) (hz : z ≠ 0) (i : Fin 4) :
    ∃ s : ℚ_[p], (move z hz).val i = s • diag z := by
  fin_cases i
  · exact ⟨(z^2)⁻¹,rfl⟩
  · exact ⟨1,(one_smul _ _).symm⟩
  · exact ⟨1,(one_smul _ _).symm⟩
  · exact ⟨1,(one_smul _ _).symm⟩

lemma equal_move {g : G' ℚ_[p]} {u : Fin 4 → ℚ_[p]} {z : ℚ_[p]} (hz : z ≠ 0)
    (h : ∀ i, ∃ U : Orbit.Small ℚ_[p], LocalUnit U ∧ U * diag z = u i • g.val i) :
    localClass (project (move z hz)) = localClass (project g) := by
  rw [localClass_eq_iff,← map_inv,← map_mul,project_mem_K_iff]
  intro i
  obtain ⟨U,hU,he⟩ := h i
  obtain ⟨s,hs⟩ := move_projective z hz i
  have hh : U * (move z hz).val i = (s*u i) • g.val i := by
    rw [hs,Matrix.mul_smul,he,smul_smul]
  refine ⟨s*u i,?_⟩
  change LocalUnit ((s*u i) • (g.val i * ((move z hz).val i)⁻¹))
  rw [← Matrix.smul_mul,← hh,Matrix.mul_nonsing_inv_cancel_right _ _ ((move z hz).isUnit_det i)]
  exact hU

theorem exhaust {B : Mat ℚ_[p]} (h2 : ‖(2:ℚ_[p])‖ = 1) (hint : LocalLift.integral B)
    (hpairs : PairUnits B) (hcent : ∀ i, Centered (quarticOf B i))
    {q : LocalCoset p} (hq : q ∈ choices B) :
    ∃ t : ℚ_[p], t ≠ 0 ∧ ‖t‖ ≤ 1 ∧ ‖disc (quarticOf B 0)‖ ≤ ‖t‖^2 ∧
      ∀ z : ℚ_[p], ∀ hz : z ≠ 0, ‖z‖ = ‖t‖ → localClass (project (move z hz)) = q := by
  obtain ⟨v,rfl,hv⟩ := hq
  obtain ⟨g,rfl⟩ := project_surjective v
  rw [project_smul] at hv
  choose u t hu ht hmax hd h using fun i =>
    (hcent i).factor h2 (g.isUnit_det i).ne_zero (integral_quarticOf hint i)
      (integral_quarticOf hv i) (transforms_quarticOf g.val B g.property i)
  choose U hU hf using fun i => h i (t i) rfl
  have hs := same_gap hU hu ht hf hv hpairs
  refine ⟨t 0,ht 0,hmax 0,hd 0,fun z hz hh => ?_⟩
  exact equal_move (u := u) hz (fun i => h i z (hh.trans (hs i).symm))

lemma diag_mul_le {t s u : ℚ_[p]} {M : Orbit.Small ℚ_[p]} (hM : LocalUnit M)
    (he : M * diag t = u • diag s) : ‖s‖ ≤ ‖t‖ := by
  have hv : IsUnit M.det := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by rw [hM.2]; exact one_pos))
  have hinv : M⁻¹ * (u • diag s) = diag t := by
    rw [← he,← mul_assoc,Matrix.nonsing_inv_mul _ hv,one_mul]
  have h₀ : M⁻¹ 0 0 * u = 1 := by
    simpa [diag,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun m => m 0 0) hinv
  have h₁ : M 1 1 * t = u*s := by
    simpa [diag,Matrix.mul_apply,Fin.sum_univ_two] using congrArg (fun m => m 1 1) he
  have hu : 1 ≤ ‖u‖ := calc
    1 = ‖M⁻¹ 0 0‖ * ‖u‖ := by rw [← norm_mul,h₀,norm_one]
    _ ≤ ‖u‖ := mul_le_of_le_one_left (norm_nonneg _) (hM.inv.1 0 0)
  calc
    ‖s‖ ≤ ‖u‖ * ‖s‖ := le_mul_of_one_le_left (norm_nonneg _) hu
    _ = ‖M 1 1‖ * ‖t‖ := by rw [← norm_mul,← h₁,norm_mul]
    _ ≤ ‖t‖ := mul_le_of_le_one_left (norm_nonneg _) (hM.1 1 1)

theorem move_le {s t : ℚ_[p]} {hs : s ≠ 0} {ht : t ≠ 0}
    (h : localClass (project (move t ht)) = localClass (project (move s hs))) :
    ‖s‖ ≤ ‖t‖ := by
  rw [localClass_eq_iff,← map_inv,← map_mul,project_mem_K_iff] at h
  obtain ⟨u,hu⟩ := h 1
  change LocalUnit (u • (diag s * (diag t)⁻¹)) at hu
  apply diag_mul_le (u := u) hu
  rw [Matrix.smul_mul,mul_assoc, Matrix.nonsing_inv_mul _ (by
    rw [isUnit_iff_ne_zero]; simpa [diag,Matrix.det_fin_two] using ht),mul_one]

end TwoMarked.QuarticGap
