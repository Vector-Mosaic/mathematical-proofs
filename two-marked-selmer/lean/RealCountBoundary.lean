import Mathlib

/-! # Homogeneous level sets are null outside level zero -/
open Filter Topology MeasureTheory
open scoped Pointwise
noncomputable section
namespace TwoMarked.RealCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem ae_avoid_level (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : Continuous f) {d : ℕ} (hd : d ≠ 0)
    (h : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = c^d * f x)
    {t : ℝ} (ht : t ≠ 0) : ∀ᵐ x ∂μ, f x ≠ t := by
  let F := {x | f x = t}
  let A (r : ℝ) := Real.exp r • F
  have hm : MeasurableSet F := measurableSet_eq_fun hf.measurable measurable_const
  have hs : ∀ r, MeasurableSet (A r) := fun r => hm.const_smul₀ _
  have he (r : ℝ) (y : E) (hy : y ∈ A r) : f y = Real.exp r ^ d * t := by
    obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp hy
    rw [h _ (Real.exp_pos r) x,show f x = t from hx]
  have hp : Pairwise (Function.onFun Disjoint A) := by
    intro r s hrs
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh := mul_right_cancel₀ ht ((he _ x hx).symm.trans (he _ x hy))
    exact hrs (Real.exp_injective ((pow_left_inj₀ (Real.exp_pos r).le (Real.exp_pos s).le hd).mp hh))
  have hz : μ F = 0 := by
    by_contra hF
    apply Set.not_countable_univ (α := ℝ)
    refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hs hp).mono ?_
    intro r _
    change 0 < μ (Real.exp r • F)
    rw [Measure.addHaar_smul]
    exact pos_of_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hF)
  rw [ae_iff]
  simpa [F] using hz

theorem ae_stable_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : Continuous f) {d : ℕ} (hd : d ≠ 0)
    (h : ∀ c : ℝ, 0 < c → ∀ x, f (c • x) = c^d * f x)
    {t : ℝ} (ht : t ≠ 0) :
    ∀ᵐ x ∂μ, ∀ᶠ y in 𝓝 x, (f y ≤ t ↔ f x ≤ t) := by
  filter_upwards [ae_avoid_level μ hf hd h ht] with x hx
  rcases hx.lt_or_gt with h₁|h₁
  · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const h₁] with y hy
    exact iff_of_true hy.le h₁.le
  · filter_upwards [continuousAt_const.eventually_lt hf.continuousAt h₁] with y hy
    exact iff_of_false hy.not_ge h₁.not_ge

end TwoMarked.RealCount

