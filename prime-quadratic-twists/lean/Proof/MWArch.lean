import MBasic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# The archimedean factor on the positive strip

The norm of the complex gamma integral is bounded by the same integral
at the real part. The resulting real majorant is continuous on a compact
interval, independently of the height of the original argument.
-/

noncomputable section
namespace PrimeTwists.Moment
open Set Filter
open scoped Topology Real

private theorem arch_pos (E : ShortCurve) : 0 < √(conductor E) / (2 * π) := by
  have h : conductor E ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr (WeierstrassCurve.algorithmicConductor_ne_bot ℤ E.model)
  exact div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))) Real.two_pi_pos

theorem analytic_arch (E : ShortCurve) {z : ℂ} (hz : -1 < z.re) :
    AnalyticAt ℂ (arch E) z := by
  have hg : AnalyticAt ℂ Complex.Gamma (1+z) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hp : 0 < (1+z).re := by simp; linarith
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hp)] with w hw
    exact Complex.differentiableAt_Gamma _ fun n h =>
      not_lt_of_ge (by rw [h]; simp) hw
  have hc : (((√(conductor E)/(2 * π) : ℝ) : ℂ)) ∈ Complex.slitPlane := Or.inl (arch_pos E)
  exact (analyticAt_const.cpow analyticAt_id hc).mul (hg.comp (analyticAt_const.add analyticAt_id))

theorem arch_zero (E : ShortCurve) : arch E 0 = 1 := by
  simp [arch, Complex.Gamma_one]

theorem arch_bound (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 10 ≤ z.re → z.re ≤ 12 → ‖arch E z‖ ≤ C := by
  let A := √(conductor E) / (2*π)
  have hA : 0 < A := arch_pos E
  let B (x : ℝ) := A^x * Real.Gamma (1+x)
  have hc : ContinuousOn B (Icc 10 12) := by
    refine (Real.continuous_const_rpow hA.ne').continuousOn.mul ?_
    intro x hx
    have hh : 0 < 1+x := by linarith [hx.1]
    have h : DifferentiableAt ℝ Real.Gamma (1+x) :=
      Real.differentiableAt_Gamma fun n => ne_of_gt (lt_of_le_of_lt (by simp) hh)
    exact (h.continuousAt.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left ..), ?_⟩
  intro z hlo hhi
  apply le_trans _ ((hC ⟨z.re, ⟨hlo,hhi⟩, rfl⟩).trans (le_max_right 1 C))
  rw [arch, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (arch_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hA.le _)
  simpa using Complex.norm_Gamma_le_Gamma_re (s := 1+z) (by simp; linarith)

#print axioms analytic_arch
#print axioms arch_zero
#print axioms arch_bound

end PrimeTwists.Moment
