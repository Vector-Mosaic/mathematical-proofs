import ITStrip

/-!
# A disk of analytic continuation with coefficients varying in a strip

An inner disk gives a geometric majorant uniform in the full closed strip.
All differentiations use sums in one complex variable.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter Metric Set
open scoped Topology

/-- Sum in t about T, with coefficients depending on z. -/
def diskSum (b : ℕ → ℂ → ℂ) (T : ℝ) (z t : ℂ) : ℂ :=
  ∑' n, b n z * (t - (T : ℂ)) ^ n

variable {A R C r T : ℝ} {z t : ℂ} {b : ℕ → ℂ → ℂ}

private theorem majorant (hR : 0 < R) (hr₀ : 0 ≤ r) (hr : r < R) (C : ℝ) :
    HasSum (fun n : ℕ => C * (r / R) ^ n) (C * (1 - r / R)⁻¹) :=
  (hasSum_geometric_of_lt_one (div_nonneg hr₀ hR.le) ((div_lt_one hR).mpr hr)).mul_left C

private theorem term_bound {x : ℂ} {n : ℕ} (hx : ‖x‖ ≤ C * (R⁻¹) ^ n)
    (ht : dist t (T : ℂ) ≤ r) :
    ‖x * (t - (T : ℂ)) ^ n‖ ≤ C * (r / R) ^ n := by
  rw [norm_mul, norm_pow, ← dist_eq_norm, div_eq_mul_inv, mul_comm r, mul_pow, ← mul_assoc]
  exact mul_le_mul hx (pow_le_pow_left₀ dist_nonneg ht n) (by positivity)
    ((norm_nonneg x).trans hx)

/-- Both a fixed coefficient sequence and the diagonal are covered by this
one-variable estimate. Work in a strictly smaller disk around T at each point. -/
private theorem diff_power_sum {U : Set ℂ} (hU : IsOpen U) (hR : 0 < R) (T : ℝ)
    {a : ℕ → ℂ → ℂ} (ha : ∀ n, DifferentiableOn ℂ (a n) U)
    (hb : ∀ n, ∀ w ∈ U, ‖a n w‖ ≤ C * (R⁻¹) ^ n) :
    DifferentiableOn ℂ (fun w => ∑' n, a n w * (w - (T : ℂ)) ^ n)
      (U ∩ ball (T : ℂ) R) := by
  intro w hw
  obtain ⟨r,hwr,hr⟩ := exists_between (mem_ball.mp hw.2)
  have hr₀ := dist_nonneg.trans hwr.le
  have ho : IsOpen (U ∩ ball (T : ℂ) r) := hU.inter isOpen_ball
  have h := differentiableOn_tsum_of_summable_norm
    (F := fun n w => a n w * (w - (T : ℂ)) ^ n)
    (majorant hR hr₀ hr C).summable
    (fun n => ((ha n).mono inter_subset_left).mul
      ((differentiableOn_id.sub_const (T : ℂ)).pow n)) ho
    (fun n x hx => term_bound (hb n x hx.1) (mem_ball.mp hx.2).le)
  exact (h.differentiableAt (ho.mem_nhds ⟨hw.1,hwr⟩)).differentiableWithinAt

namespace StripSeries
variable (h : StripSeries b A R C)
include h

/-- Absolute convergence throughout the closed strip and open disk. -/
theorem summable_norm (hz : |z.re| ≤ A) (ht : dist t (T : ℂ) < R) :
    Summable (fun n => ‖b n z * (t - (T : ℂ)) ^ n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => term_bound (h.bound n hz) le_rfl) (majorant h.hR dist_nonneg ht C).summable

theorem hasSum (hz : |z.re| ≤ A) (ht : dist t (T : ℂ) < R) :
    HasSum (fun n => b n z * (t - (T : ℂ)) ^ n) (diskSum b T z t) :=
  (h.summable_norm hz ht).of_norm.hasSum

/-- A bound on the entire product of the closed strip with any smaller
closed disk. The constant is independent of z and t. -/
theorem norm_le (T : ℝ) (hz : |z.re| ≤ A) (ht : dist t (T : ℂ) ≤ r) (hr : r < R) :
    ‖diskSum b T z t‖ ≤ C * (1 - r / R)⁻¹ :=
  (h.hasSum hz (ht.trans_lt hr)).norm_le_of_bounded
    (majorant h.hR (dist_nonneg.trans ht) hr C) (fun n => term_bound (h.bound n hz) ht)

theorem locally_bounded (T : ℝ) (hz : |z.re| < A) (ht : dist t (T : ℂ) < R) :
    ∃ M : ℝ, ∀ᶠ w : ℂ × ℂ in 𝓝 (z,t), ‖diskSum b T w.1 w.2‖ ≤ M := by
  obtain ⟨r,htr,hr⟩ := exists_between ht
  refine ⟨C * (1 - r / R)⁻¹, ?_⟩
  have ho := (isOpen_strip A).prod (isOpen_ball (x := (T : ℂ)) (ε := r))
  filter_upwards [ho.mem_nhds (show (z,t) ∈ _ from ⟨hz,htr⟩)] with w hw
  exact h.norm_le T (le_of_lt hw.1) (mem_ball.mp hw.2).le hr

theorem diff_left (T : ℝ) (ht : dist t (T : ℂ) < R) :
    DifferentiableOn ℂ (fun z => diskSum b T z t) {z | |z.re| < A} :=
  differentiableOn_tsum_of_summable_norm
    (F := fun n z => b n z * (t - (T : ℂ)) ^ n)
    (majorant h.hR dist_nonneg ht C).summable
    (fun n => (h.diff n).mul_const _) (isOpen_strip A)
    (fun n _ hz => term_bound (h.bound n (le_of_lt hz)) le_rfl)

theorem diff_right (T : ℝ) (hz : |z.re| ≤ A) :
    DifferentiableOn ℂ (diskSum b T z) (ball (T : ℂ) R) := by
  have h' := diff_power_sum (a := fun n _ => b n z) isOpen_univ h.hR T
    (fun _ => differentiableOn_const _) (fun n _ _ => h.bound n hz)
  rw [univ_inter] at h'
  exact h'

theorem diff_diag (T : ℝ) :
    DifferentiableOn ℂ (fun z => diskSum b T z z)
      ({z : ℂ | |z.re| < A} ∩ ball (T : ℂ) R) :=
  diff_power_sum (isOpen_strip A) h.hR T h.diff (fun n _ hz => h.bound n (le_of_lt hz))

/-- Differentiate with t fixed. This equality holds at every point of
the open strip, with no reduction in the disk of convergence. -/
theorem hasSum_deriv (T : ℝ) (hz : |z.re| < A) (ht : dist t (T : ℂ) < R) :
    HasSum (fun n => deriv (b n) z * (t - (T : ℂ)) ^ n)
      (deriv (fun w => diskSum b T w t) z) := by
  have he := hasSum_deriv_of_summable_norm
    (F := fun n w => b n w * (t - (T : ℂ)) ^ n)
    (majorant h.hR dist_nonneg ht C).summable
    (fun n => (h.diff n).mul_const _) (isOpen_strip A)
    (fun n _ hw => term_bound (h.bound n (le_of_lt hw)) le_rfl) hz
  have hd (n : ℕ) := deriv_mul_const ((h.diff n).differentiableAt
    ((isOpen_strip A).mem_nhds hz)) ((t - (T : ℂ)) ^ n)
  simp_rw [hd] at he
  exact he

theorem deriv_eq (T : ℝ) (hz : |z.re| < A) (ht : dist t (T : ℂ) < R) :
    deriv (fun w => diskSum b T w t) z =
      ∑' n, deriv (b n) z * (t - (T : ℂ)) ^ n :=
  (h.hasSum_deriv T hz ht).tsum_eq.symm

/-- The first derivative at zero is analytic in the disk variable.
Its geometric majorant follows from the Cauchy estimate on the strip. -/
theorem analytic_deriv_zero (T : ℝ) :
    AnalyticOnNhd ℂ (fun t => deriv (fun z => diskSum b T z t) 0) (ball (T : ℂ) R) := by
  have h' := diff_power_sum (a := fun n _ => deriv (b n) 0) isOpen_univ h.hR T
    (fun _ => differentiableOn_const _) (fun n _ _ => h.bound_deriv_zero n)
  rw [univ_inter] at h'
  apply (h'.analyticOnNhd isOpen_ball).congr isOpen_ball
  intro t ht
  exact (h.deriv_eq T (by simpa using h.hA) (mem_ball.mp ht)).symm

end StripSeries

#print axioms StripSeries.hasSum
#print axioms StripSeries.norm_le
#print axioms StripSeries.locally_bounded
#print axioms StripSeries.diff_left
#print axioms StripSeries.diff_right
#print axioms StripSeries.diff_diag
#print axioms StripSeries.hasSum_deriv
#print axioms StripSeries.deriv_eq
#print axioms StripSeries.analytic_deriv_zero

end PrimeTwists.Moment
