import MLFourier

/-!
# Periodic twists of a weight-two L-series

No multiplicativity of the periodic function is required. We work
with the shifted variable s = 3/2 + t.
-/

noncomputable section

namespace PrimeTwists.Moment

open PeriodicL UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

private theorem summable_periodic {N : ℕ} [NeZero N]
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    {h : ℕ → ℂ} (hh : ∀ n, ‖h n‖ ≤ 1) {s : ℂ} (hs : 2 < s.re) :
    Summable (fun n : ℕ => ‖(qExpansion 1 f).coeff n * h n‖ / (n : ℝ) ^ s.re) := by
  have hbase : Summable (fun n : ℕ => (qExpansion 1 f).coeff n / (n : ℂ) ^ s) := by
    simpa using (CuspForm.hasSum_L (by decide : (0 : ℤ) < 2) f (s := s)
      (by norm_num; linarith)).summable
  apply hbase.norm.of_nonneg_of_le (fun n => by positivity)
  intro n
  rw [norm_mul, norm_div, Complex.norm_natCast_cpow_of_re_ne_zero n (by linarith : s.re ≠ 0)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hh n))
    (by positivity)

/-- A constant depending only on the fixed modular curve data suffices
for every bounded periodic twist, including nonprimitive ones. -/
theorem periodic_L {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ}
    (hmod : ModularInput N w) (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ h : ℕ → ℂ, Function.Periodic h r →
      (∀ n, ‖h n‖ ≤ 1) → ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {t | -1/4 < t.re} ∧
      (∀ t : ℂ, 2 < t.re → LSeriesHasSum
        (fun n => (E.model.LFunction n : ℂ) * h n) (3/2 + t) (L t)) ∧
      (∀ t : ℂ, -1/8 ≤ t.re → ‖t‖ ≤ 405 → ‖L t‖ ≤ C * (r : ℝ)) := by
  obtain ⟨_, f, _, hq, _⟩ := hmod E
  obtain ⟨A, hA, hbound⟩ := envelope_cusp f
  obtain ⟨B, hB, hestimate⟩ := transform_bound
  refine ⟨B * A, mul_pos hB hA, ?_⟩
  intro r hr h hp hh
  let : NeZero r := ⟨hr.ne'⟩
  have henv := envelope_periodicSum f r hh hbound
  have hD : 0 ≤ A * r := by positivity
  refine ⟨transform (periodicSum f r h),
    analytic_transform hD (continuous_periodicSum f r h) henv, ?_, ?_⟩
  · intro t ht
    apply (LSeriesHasSum_congr (f := fun n => (qExpansion 1 f).coeff n * h n)
      (3/2 + t) _ (fun {n} hn => by rw [hq n hn])).mp
    refine transform_hasSum ?_ (hasSum_periodicSum f hp) t ht ?_
    · rw [CuspFormClass.qExpansion_coeff_zero f one_pos (widthOne _), zero_mul]
    · exact summable_periodic f hh (by norm_num; linarith)
  · intro t ht ht'
    rw [mul_assoc]
    exact hestimate hD henv t ht ht'

#print axioms periodic_L

end PrimeTwists.Moment
