import Mathlib

/-! # Counting fibres over countable partitions

A countable family of injective charts measures all distinct preimages,
including on loci with nontrivial stabilizer.
-/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian.Area

variable {E F ι : Type}

theorem card_union [Countable ι] {s : ι → Set E}
    (hd : Pairwise (Function.onFun Disjoint s)) :
    ((⋃ i, s i).encard : ℝ≥0∞) = ∑' i, ((s i).encard : ℝ≥0∞) := by
  let _ : MeasurableSpace E := ⊤
  have hm (S : Set E) : MeasurableSet S := trivial
  simp_rw [← Measure.count_apply (hm _)]
  exact measure_iUnion hd (fun _ => hm _)

/-- Fibre size, including the value infinity. -/
def count (f : E → F) (S : Set E) (y : F) : ℝ≥0∞ :=
  ((S ∩ f ⁻¹' {y}).encard : ℝ≥0∞)

theorem count_union [Countable ι] (f : E → F) {s : ι → Set E}
    (hd : Pairwise (Function.onFun Disjoint s)) (y : F) :
    count f (⋃ i, s i) y = ∑' i, count f (s i) y := by
  unfold count
  rw [iUnion_inter]
  apply card_union
  intro i j hij
  exact (hd hij).mono (inter_subset_left) (inter_subset_left)

theorem injective_count {f : E → F} {s : Set E} (h : InjOn f s) :
    count f s = (f '' s).indicator 1 := by
  ext y
  by_cases hy : y ∈ f '' s
  · rw [indicator_of_mem hy]
    obtain ⟨x,hx,rfl⟩ := hy
    have he : s ∩ f ⁻¹' {f x} = {x} := by
      ext z
      constructor
      · exact fun hz => h hz.1 hx hz.2
      · rintro rfl
        exact ⟨hx,rfl⟩
    simp [count,he]
  · have he : s ∩ f ⁻¹' {y} = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun z hz => hy ⟨z,hz.1,hz.2⟩
    simp [indicator_of_notMem hy,count,he]

end TwoMarked.Jacobian.Area
