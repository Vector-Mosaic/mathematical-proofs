import JacobianFibre

/-! # Local scaling yields the multiplicity-area formula -/
open MeasureTheory Set Topology
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian.Area
variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F] [TopologicalSpace F]
  [TopologicalSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
  {μ : Measure E} {ν : Measure F} {f : E → F} {A : Set E} {J : ℝ≥0∞}

/-- Near each point there is an injective chart with a fixed image factor
    for all measurable subsets in the domain. -/
def Scales (μ : Measure E) (ν : Measure F) (f : E → F) (A : Set E) (J : ℝ≥0∞) : Prop :=
  ContinuousOn f A ∧ ∀ x ∈ A, ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f (A ∩ U) ∧
    ∀ ⦃s⦄, s ⊆ A ∩ U → MeasurableSet s → MeasurableSet (f '' s) ∧ ν (f '' s) = J * μ s

theorem Scales.partition (h : Scales μ ν f A J) (hm : MeasurableSet A) :
    ∃ s : ℕ → Set E, (⋃ n, s n) = A ∧ Pairwise (Function.onFun Disjoint s) ∧
      ∀ n, MeasurableSet (s n) ∧ InjOn f (s n) ∧
        ∀ ⦃r⦄, r ⊆ s n → MeasurableSet r →
          MeasurableSet (f '' r) ∧ ν (f '' r) = J * μ r := by
  rcases A.eq_empty_or_nonempty with hA | ⟨x,hx⟩
  · subst A
    refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
    · simp
    · exact fun _ _ _ => disjoint_bot_left
    · simp
  choose U hU using fun x : A => h.2 x x.2
  obtain ⟨T,hT,he⟩ := TopologicalSpace.isOpen_iUnion_countable U (fun x => (hU x).1)
  have sub : A ⊆ ⋃ t ∈ T, U t := by
    rw [he]
    exact fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(hU ⟨y,hy⟩).2.1⟩
  obtain ⟨t,ht,_⟩ := mem_iUnion₂.mp (sub hx)
  obtain ⟨u,hu⟩ := hT.exists_eq_range ⟨t,ht⟩
  let S (n : ℕ) := A ∩ U (u n)
  have ms (n) : MeasurableSet (S n) := hm.inter (hU _).1.measurableSet
  refine ⟨disjointed S,?_,disjoint_disjointed S,?_⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) (fun y hy => ?_)
    obtain ⟨v,hv,hvy⟩ := mem_iUnion₂.mp (sub hy)
    rw [hu] at hv
    obtain ⟨n,rfl⟩ := hv
    exact mem_iUnion.mpr ⟨n,hy,hvy⟩
  · intro n
    have sn := disjointed_le S n
    have mn := MeasurableSet.disjointed ms n
    exact ⟨mn,(hU (u n)).2.2.1.mono sn,fun _ hr => (hU (u n)).2.2.2 (hr.trans sn)⟩

theorem Scales.image (h : Scales μ ν f A J) (hm : MeasurableSet A) :
    MeasurableSet (f '' A) := by
  obtain ⟨s,hu,_,hs⟩ := h.partition hm
  rw [← hu,image_iUnion]
  exact MeasurableSet.iUnion (fun i => ((hs i).2.2 (subset_refl _) (hs i).1).1)

theorem Scales.measurable_count (h : Scales μ ν f A J) (hm : MeasurableSet A) :
    Measurable (count f A) := by
  obtain ⟨s,hu,hd,hs⟩ := h.partition hm
  have he : count f A = fun y => ∑' i, count f (s i) y := by
    rw [← hu]
    exact funext (count_union f hd)
  rw [he]
  refine Measurable.tsum fun i => ?_
  rw [injective_count (hs i).2.1]
  exact measurable_one.indicator ((hs i).2.2 (subset_refl _) (hs i).1).1

end TwoMarked.Jacobian.Area
