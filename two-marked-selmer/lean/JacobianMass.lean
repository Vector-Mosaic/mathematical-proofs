import JacobianIsometry

/-! # Additive Haar measure on ultrametric balls is invariant under isometries -/
open MeasureTheory Metric Filter Set Topology
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace TwoMarked.Jacobian.Ultra

variable {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {x : E} {r : ℝ}

omit [IsUltrametricDist E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_dist {s : Set E}
    (h : ∀ u ∈ s, ∀ v ∈ s, dist (f u) (f v) = dist u v) :
    ContinuousOn f s ∧ InjOn f s := by
  constructor
  · intro y hy
    apply Metric.continuousWithinAt_iff.mpr
    exact fun ε hε => ⟨ε,hε,fun {z} hz h' => (h z hz y hy).trans_lt h'⟩
  · intro y hy z hz he
    simpa only [he,dist_self,eq_comm,dist_eq_zero] using h y hy z hz

omit [ProperSpace E] in
theorem mass_test (surj : f '' ball x r = ball (f x) r)
    (iso : ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist (f u) (f v) = dist u v)
    (y : E) (s : ℝ) :
    μ (f ⁻¹' ball y s ∩ ball x r) = μ (ball y s ∩ ball (f x) r) := by
  by_cases ne : (ball y s ∩ ball (f x) r).Nonempty
  · obtain ⟨z,hz,hb⟩ := ne
    rw [← surj] at hb
    obtain ⟨u,hu,rfl⟩ := hb
    have e : f ⁻¹' ball y s ∩ ball x r = ball u (min s r) := by
      rw [IsUltrametricDist.ball_eq_of_mem hz]
      ext v
      have ev := IsUltrametricDist.ball_eq_of_mem hu
      constructor
      · rintro ⟨hv,hv'⟩
        have he := iso v hv' u hu
        rw [ev] at hv'
        exact lt_min (he.symm.trans_lt hv) hv'
      · intro hv
        have h₁ : v ∈ ball x r := by
          rw [ev]
          exact ball_subset_ball (min_le_right _ _) hv
        exact ⟨(iso v h₁ u hu).trans_lt ((lt_min_iff.mp hv).1),h₁⟩
    rw [e, IsUltrametricDist.ball_eq_of_mem hz,
      IsUltrametricDist.ball_eq_of_mem (show f u ∈ ball (f x) r from
        surj ▸ mem_image_of_mem f hu),show ball (f u) s ∩ ball (f u) r = ball (f u) (min s r) by
        ext v; simp [lt_min_iff]]
    exact translate _ _ _ _
  · have em : f ⁻¹' ball y s ∩ ball x r = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro u ⟨hu,hx⟩
      exact ne ⟨f u,hu,surj ▸ mem_image_of_mem f hx⟩
    rw [em, Set.not_nonempty_iff_eq_empty.mp ne]

theorem on_ball (surj : f '' ball x r = ball (f x) r)
    (iso : ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist (f u) (f v) = dist u v) :
    (μ.restrict (ball x r)).map f = μ.restrict (ball (f x) r) := by
  have hμ : IsFiniteMeasure (μ.restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm : AEMeasurable f (μ.restrict (ball x r)) :=
    (continuous_dist iso).1.aemeasurable measurableSet_ball
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans basis.borel_eq_generateFrom) pi_system ?_ ?_
  · rintro _ ⟨y,s,rfl⟩
    rw [Measure.map_apply_of_aemeasurable hm measurableSet_ball,
      Measure.restrict_apply' measurableSet_ball,Measure.restrict_apply measurableSet_ball]
    exact mass_test μ surj iso y s
  · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ,Set.preimage_univ,
      Measure.restrict_apply_univ,Measure.restrict_apply_univ]
    exact translate _ _ _ _

theorem image_ball (surj : f '' ball x r = ball (f x) r)
    (iso : ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist (f u) (f v) = dist u v)
    {S : Set E} (hs : MeasurableSet S) (sub : S ⊆ ball x r) :
    μ (f '' S) = μ S := by
  obtain ⟨hc,hi⟩ := continuous_dist iso
  have hm := hs.image_of_continuousOn_injOn (hc.mono sub) (hi.mono sub)
  have he := congrArg (fun ν : Measure E => ν (f '' S)) (on_ball μ surj iso)
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable measurableSet_ball) hm,
    Measure.restrict_apply' measurableSet_ball,Measure.restrict_apply hm,
    Set.inter_eq_left.mpr (show f '' S ⊆ ball (f x) r from surj ▸ image_mono sub)] at he
  rw [← he]
  congr 1
  ext y
  constructor
  · rintro ⟨⟨z,hz,hy⟩,hu⟩
    exact hi (sub hz) hu hy ▸ hz
  · exact fun hy => ⟨mem_image_of_mem f hy,sub hy⟩

end TwoMarked.Jacobian.Ultra
