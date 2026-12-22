import QuarticTensorGap
import QuarticGapCoset

/-! # Finite integral cosets and the good-reduction case -/

noncomputable section
namespace TwoMarked.QuarticGap
open TwoMarked.Orbit TwoMarked.Glue
variable {p : ℕ} [Fact p.Prime]

lemma tensor_bound {B : Mat ℚ_[p]} (hint : LocalLift.integral B)
    (g : G' ℚ_[p]) (hout : LocalLift.integral (g • B)) :
    Bounded ‖disc (quarticOf B 0)‖ g := by
  obtain ⟨a,b,r,s,h⟩ : ∃ a b r s, label B = (a,b,r,s) :=
    ⟨(label B).1,(label B).2.1,(label B).2.2.1,(label B).2.2.2,rfl⟩
  rw [disc_quarticOf h 0]
  exact tensor_gap h hint g hout

lemma choices_subset {B : Mat ℚ_[p]} (hint : LocalLift.integral B) :
    choices B ⊆ boundedCosets p ‖disc (quarticOf B 0)‖ := by
  rintro q ⟨g,rfl,hg⟩
  obtain ⟨u,rfl⟩ := project_surjective g
  exact ⟨u,tensor_bound hint u hg,rfl⟩

theorem finite_choices {B : Mat ℚ_[p]} (hint : LocalLift.integral B)
    (hn : disc (quarticOf B 0) ≠ 0) : (choices B).Finite :=
  (finite_bounded p (norm_pos_iff.mpr hn)).subset (choices_subset hint)

theorem choices_unit {B : Mat ℚ_[p]} (hint : LocalLift.integral B)
    (hu : ‖disc (quarticOf B 0)‖ = 1) : choices B = {localClass 1} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨choices_one.mpr hint,?_⟩
  rintro q hq
  have h := choices_subset hint hq
  rw [hu] at h
  obtain ⟨g,hg,rfl⟩ := h
  symm
  rw [localClass_eq_iff,inv_one,mul_one]
  exact unit_coset hg

end TwoMarked.QuarticGap
