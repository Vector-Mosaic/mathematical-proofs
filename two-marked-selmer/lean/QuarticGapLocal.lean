import QuarticGapChoices
import RealCountQuarticRing

/-! # Local constancy of the actual set of integralizing cosets -/

noncomputable section
namespace TwoMarked.QuarticGap
open TwoMarked.Orbit TwoMarked.Glue Filter Topology
variable {p : ℕ} [Fact p.Prime]

lemma clopen_integral (p : ℕ) [Fact p.Prime] :
    IsClopen {B : Mat ℚ_[p] | LocalLift.integral B} := by
  have H : IsClopen {x : ℚ_[p] | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using
      (show IsClopen (Metric.closedBall (0:ℚ_[p]) 1) from
        ⟨Metric.isClosed_closedBall, IsUltrametricDist.isOpen_closedBall _ one_ne_zero⟩)
  simp only [LocalLift.integral,Set.ofPred_forall]
  exact isClopen_iInter_of_finite fun a => isClopen_iInter_of_finite fun b =>
    H.preimage (continuous_id.matrix_elem a b)

lemma clopen_choices (q : LocalCoset p) :
    IsClopen {B : Mat ℚ_[p] | q ∈ choices B} := by
  obtain ⟨g,hg⟩ := Quotient.exists_rep q
  change localClass g = q at hg
  subst q
  obtain ⟨u,rfl⟩ := project_surjective g
  simp only [mem_choices,project_smul,G'.smul_def,transform]
  exact (clopen_integral p).preimage ((continuous_const.matrix_mul continuous_id).matrix_mul
    continuous_const)

theorem mem_choices_eventually (B : Mat ℚ_[p]) (q : LocalCoset p) :
    ∀ᶠ C in 𝓝 B, q ∈ choices C ↔ q ∈ choices B := by
  by_cases h : q ∈ choices B
  · exact ((clopen_choices q).isOpen.eventually_mem h).mono fun _ hc => iff_of_true hc h
  · exact ((clopen_choices q).isClosed.isOpen_compl.eventually_mem h).mono fun _ hc => iff_of_false hc h


theorem choices_locally_constant {B : Mat ℚ_[p]} (hint : LocalLift.integral B)
    (hn : disc (quarticOf B 0) ≠ 0) : ∀ᶠ C in 𝓝 B, choices C = choices B := by
  let r := ‖disc (quarticOf B 0)‖
  have hr : 0 < r := norm_pos_iff.mpr hn
  have hs : IsOpen {x : ℚ_[p] | ‖x‖ = r} := by
    simpa [Metric.sphere, dist_zero_right] using IsUltrametricDist.isOpen_sphere (0:ℚ_[p]) hr.ne'
  have he : ∀ᶠ C in 𝓝 B, ‖disc (quarticOf C 0)‖ = r :=
    (hs.preimage (ContinuousQuartic.continuous_quarticOf (K:=ℚ_[p]) 0).disc).eventually_mem
      (show ‖disc (quarticOf B 0)‖ = r from rfl)
  have H : ∀ᶠ C in 𝓝 B, ∀ q ∈ boundedCosets p r, q ∈ choices C ↔ q ∈ choices B :=
    (finite_bounded p hr).eventually_all.mpr fun q _ => mem_choices_eventually B q
  filter_upwards [he,H,(clopen_integral p).isOpen.eventually_mem hint] with C heq hc hi
  have hsub := choices_subset hi
  rw [heq] at hsub
  ext q
  exact ⟨fun h => (hc q (hsub h)).mp h,fun h => (hc q (choices_subset hint h)).mpr h⟩

#print axioms choices_locally_constant
#print axioms choices_unit

end TwoMarked.QuarticGap
