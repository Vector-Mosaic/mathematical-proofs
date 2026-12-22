import Mathlib

/-! # The strict inverse theorem with identity derivative over an ultrametric field -/
open MeasureTheory Metric Filter Set Topology
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace TwoMarked.Jacobian.Ultra

section Local
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
  [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]

theorem ball_isometry {f : E → E} {x : E}
    (h : HasStrictFDerivAt f (ContinuousLinearMap.id K E) x) :
    ∃ r > 0, f '' ball x r = ball (f x) r ∧
      ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist (f u) (f v) = dist u v := by
  obtain ⟨S,hS,hlin⟩ := h.approximates_deriv_on_nhds (c := 1/2) (Or.inr (by norm_num))
  have iso : ∀ u ∈ S, ∀ v ∈ S, dist (f u) (f v) = dist u v := by
    intro u hu v hv
    by_cases e : u = v
    · simp [e]
    have he : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr e)
    have hh : ‖f u - f v - (u-v)‖ < ‖u-v‖ := by
      apply lt_of_le_of_lt (hlin u hu v hv)
      norm_num
      linarith
    have hmax := IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (x := f u - f v) (y := -(u-v))
      (by simp only [norm_neg, ← sub_eq_add_neg]; exact hh.trans_le (le_max_right _ _))
    simpa only [dist_eq_norm,norm_neg] using hmax
  have hmap : f '' S ∈ 𝓝 (f x) := by
    rw [← h.map_nhds_eq_of_surj (by simp)]
    exact image_mem_map hS
  obtain ⟨r,rp,hr⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨s,sp,hs⟩ := Metric.mem_nhds_iff.mp hmap
  have sub := (ball_subset_ball (min_le_left r s) (x := x)).trans hr
  have hx : x ∈ S := mem_of_mem_nhds hS
  refine ⟨min r s, lt_min rp sp, ?_, fun u hu v hv => iso u (sub hu) v (sub hv)⟩
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    rwa [Metric.mem_ball,iso u (sub hu) x hx]
  · intro hz
    obtain ⟨u,hu,rfl⟩ := hs (ball_subset_ball (min_le_right _ _) hz)
    refine ⟨u,?_,rfl⟩
    rwa [Metric.mem_ball,← iso u hu x hx]
end Local

section Measure
variable {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

def balls (E : Type) [NormedAddCommGroup E] := {S : Set E | ∃ x r, S = ball x r}

omit [IsUltrametricDist E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem basis : TopologicalSpace.IsTopologicalBasis (balls E) := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨x,r,rfl⟩
    exact isOpen_ball
  · intro x U hx ho
    obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
    exact ⟨ball x r,⟨x,r,rfl⟩,mem_ball_self hr,h⟩

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem pi_system : IsPiSystem (balls E) := by
  rintro _ ⟨x,r,rfl⟩ _ ⟨y,s,rfl⟩ h
  rcases IsUltrametricDist.ball_subset_trichotomy x y r s with a|a|a
  · exact ⟨x,r,Set.inter_eq_left.mpr a⟩
  · exact ⟨y,s,Set.inter_eq_right.mpr a⟩
  · exact False.elim (Set.not_disjoint_iff_nonempty_inter.mpr h a)

variable (μ : Measure E) [μ.IsAddHaarMeasure]

omit [IsUltrametricDist E] [ProperSpace E] in
theorem translate (x y : E) (r : ℝ) : μ (ball x r) = μ (ball y r) := by
  simpa only [Metric.vadd_ball, vadd_eq_add,sub_add_cancel] using measure_vadd μ (x-y) (ball y r)

end Measure
end TwoMarked.Jacobian.Ultra
