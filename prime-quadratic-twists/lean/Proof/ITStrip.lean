import Mathlib

/-!
# A uniform bound on a vertical strip

Phragmén–Lindelöf uses only boundedness of each individual function.
The common bound on both edges then applies throughout the closed strip.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter Metric Set
open scoped Topology

variable {A R C : ℝ}

theorem isOpen_strip (A : ℝ) : IsOpen {z : ℂ | |z.re| < A} :=
  isOpen_lt continuous_re.abs continuous_const

/-- Transfer the same majorant from both edges to the whole strip. -/
theorem norm_le_on_strip {f : ℂ → ℂ} (hA : 0 < A)
    (hd : DifferentiableOn ℂ f {z | |z.re| < A})
    (hc : ContinuousOn f {z | |z.re| ≤ A})
    (hb : ∃ M : ℝ, ∀ z : ℂ, |z.re| ≤ A → ‖f z‖ ≤ M)
    (he : ∀ z : ℂ, |z.re| = A → ‖f z‖ ≤ C)
    {z : ℂ} (hz : |z.re| ≤ A) : ‖f z‖ ≤ C := by
  have hs : DiffContOnCl ℂ f (re ⁻¹' Ioo (-A) A) := by
    refine ⟨hd.mono (fun w hw => abs_lt.mpr hw), hc.mono (closure_minimal ?_ ?_)⟩
    · exact fun w hw => (abs_lt.mpr hw).le
    · exact isClosed_le continuous_re.abs continuous_const
  apply PhragmenLindelof.vertical_strip hs _ _ _ (abs_le.mp hz).1 (abs_le.mp hz).2
  · obtain ⟨M,hM⟩ := hb
    refine ⟨0, div_pos Real.pi_pos (by linarith), 0, Asymptotics.IsBigO.of_bound M ?_⟩
    rw [eventually_inf_principal]
    refine Eventually.of_forall fun w hw => ?_
    simpa using hM w (abs_lt.mpr hw).le
  · exact fun w hw => he w (by rw [hw, abs_neg, abs_of_pos hA])
  · exact fun w hw => he w (by rw [hw, abs_of_pos hA])

/-- Coefficients with a common geometric estimate on the two boundary lines. -/
structure StripSeries (b : ℕ → ℂ → ℂ) (A R C : ℝ) : Prop where
  hA : 0 < A
  hR : 0 < R
  diff : ∀ n, DifferentiableOn ℂ (b n) {z | |z.re| < A}
  cont : ∀ n, ContinuousOn (b n) {z | |z.re| ≤ A}
  bounded : ∀ n, ∃ M : ℝ, ∀ z : ℂ, |z.re| ≤ A → ‖b n z‖ ≤ M
  edge : ∀ n (z : ℂ), |z.re| = A → ‖b n z‖ ≤ C * (R⁻¹) ^ n

namespace StripSeries
variable {b : ℕ → ℂ → ℂ} (h : StripSeries b A R C)
include h

theorem bound (n : ℕ) {z : ℂ} (hz : |z.re| ≤ A) :
    ‖b n z‖ ≤ C * (R⁻¹) ^ n :=
  norm_le_on_strip h.hA (h.diff n) (h.cont n) (h.bounded n) (h.edge n) hz

/-- Cauchy's bound at the centre uses the full radius A. -/
theorem bound_deriv_zero (n : ℕ) :
    ‖deriv (b n) 0‖ ≤ C / A * (R⁻¹) ^ n := by
  have hd : DiffContOnCl ℂ (b n) (ball 0 A) := by
    refine ⟨(h.diff n).mono ?_, (h.cont n).mono ?_⟩
    · intro z hz
      exact lt_of_le_of_lt (abs_re_le_norm z) (by simpa [mem_ball] using hz)
    · intro z hz
      have h' := closure_ball_subset_closedBall hz
      exact le_trans (abs_re_le_norm z) (by simpa [mem_closedBall] using h')
  rw [div_mul_eq_mul_div]
  refine norm_deriv_le_of_forall_mem_sphere_norm_le h.hA hd ?_
  intro z hz
  apply h.bound n
  exact le_trans (abs_re_le_norm z) (by simpa [mem_sphere] using le_of_eq (mem_sphere.mp hz))

end StripSeries

#print axioms norm_le_on_strip
#print axioms StripSeries.bound
#print axioms StripSeries.bound_deriv_zero

end PrimeTwists.Moment
