import ClassBoundProject

/-!
# Pointwise two-torsion in cubic class groups

The norm-curve estimate and the field-rank estimate are combined in
PointsBound. We then have, uniformly for all cubic fields,

    h₂ ≤ C D^((1+ε)/6) h₂^0.4015.

The choice ε = 1/20000 leaves a strict margin at exponent 0.2785.
No assertion about the average class number enters this step.
-/

noncomputable section
open scoped Classical
open NumberField Module Finset
namespace TwoMarked.ClassBound

variable {K : Type*} [Field K] [NumberField K]


private lemma close_bound {h d C : ℝ} (hh : 1 ≤ h) (hd : 1 ≤ d) (hc : 0 < C)
    (hb : h ≤ C * d ^ ((1+1/20000:ℝ)/6) * h ^ (0.4015:ℝ)) :
    h ≤ C ^ ((1-0.4015:ℝ)⁻¹) * d^(0.2785:ℝ) := by
  have hp := zero_lt_one.trans_le hh
  have hd' := zero_lt_one.trans_le hd
  have hcut : h ^ (1-0.4015:ℝ) ≤ C * d ^ ((1+1/20000:ℝ)/6) := by
    rw [Real.rpow_sub hp,Real.rpow_one]
    exact (div_le_iff₀ (by positivity)).mpr hb
  have hup := Real.rpow_le_rpow (by positivity) hcut
    (show 0 ≤ (1-0.4015:ℝ)⁻¹ by norm_num)
  rw [← Real.rpow_mul hp.le, mul_inv_cancel₀ (by norm_num), Real.rpow_one,
    Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hd'.le] at hup
  exact hup.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) (by positivity))

theorem pointwise (h : PointsBound) : Pointwise := by
  obtain ⟨C,hC,hb⟩ := feedback h (1/20000) (by norm_num)
  refine ⟨C ^ ((1-0.4015:ℝ)⁻¹), by positivity, ?_⟩
  intro K _ _ hK
  exact close_bound (one_le_h₂ K) (one_le_D K) hC (hb K hK)

end TwoMarked.ClassBound

#print axioms TwoMarked.ClassBound.pointwise
