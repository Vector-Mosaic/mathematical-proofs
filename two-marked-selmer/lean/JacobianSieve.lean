import JacobianPatchSound
import JacobianPatchRatio
import ComparisonAdelicHit

/-! # Exact finite-place comparison for the actual diagonal sieve tests -/

noncomputable section
open MeasureTheory
open scoped TwoMarked.Comparison.PadicBox
namespace TwoMarked.Comparison.Tensor
open Coverage Jacobian.FinitePlace SectionAtlas

variable {m q p : ℕ} [NeZero m] {u : Quad m}

/-- The local forms of the input. A zero value of q makes the last condition vacuous. -/
theorem prime_chart_at [Fact p.Prime] {D : Family ℚ_[p]} (h : D.Padic)
    (hs : p = q → 101 ≤ p ∧ p ∣ m ∧ project p u ∈ Witness.splitGood p) :
    Charts (PadicBox.μ p Index) (tests u q p).weight (tests u q p).density q p := by
  let d : Sieve p := ⟨D,h,labelCell u p,label_clopen _ _,accept q p⟩
  refine ⟨_,_,d.η,d.atlas,inferInstance,?_,d.sound ?_⟩
  · exact d.mass.trans (label_mass u p)
  by_cases he : p = q
  · rw [ite_eq_left he]
    obtain ⟨hp,hd,hs⟩ := hs he
    refine d.root_ratio hp (labelCell_subset_splitCell hd hs) ?_
    intro z
    exact ⟨fun f => f he,fun h _ => h⟩
  · rw [ite_eq_right he]
    exact d.all_ratio (fun _ h => False.elim (he h))

theorem auxiliary_at [Fact p.Prime] {D : Family ℚ_[p]} (h : D.Padic)
    (hp : 101 ≤ p) :
    SplitCharts (PadicBox.μ p Index) (LocalLift.finiteWeight (splitMask p) Not) p := by
  let d : Sieve p := ⟨D,h,splitCell p,split_clopen _,Not⟩
  exact ⟨_,_,d.η,d.atlas,inferInstance,d.mass.trans (split_mass p),
    d.sound (d.nonroot_ratio hp (Set.Subset.refl _) (fun _ => Iff.rfl))⟩

theorem prime_charts_of (ha : ∀ (p : ℕ) [Fact p.Prime], ∃ D : Family ℚ_[p], D.Padic)
    [Fact q.Prime] (hq : 101 ≤ q) (hd : q ∣ m)
    (hs : project q u ∈ Witness.splitGood q) : PrimeCharts u q := by
  intro p h
  obtain ⟨D,hD⟩ := ha p
  refine prime_chart_at hD ?_
  rintro rfl
  exact ⟨hq,hd,hs⟩

theorem unrestricted_charts_of (ha : ∀ (p : ℕ) [Fact p.Prime], ∃ D : Family ℚ_[p], D.Padic)
    (u : Quad m) : PrimeCharts u 0 := by
  intro p h
  obtain ⟨D,hD⟩ := ha p
  exact prime_chart_at hD (fun e => False.elim (h.out.ne_zero e))

theorem auxiliary_charts_of (ha : ∀ (p : ℕ) [Fact p.Prime], ∃ D : Family ℚ_[p], D.Padic) :
    AuxiliaryCharts := by
  intro p h hp
  obtain ⟨D,hD⟩ := ha p
  exact auxiliary_at hD hp

end TwoMarked.Comparison.Tensor
#print axioms TwoMarked.Comparison.Tensor.prime_charts_of
#print axioms TwoMarked.Comparison.Tensor.unrestricted_charts_of
#print axioms TwoMarked.Comparison.Tensor.auxiliary_charts_of
