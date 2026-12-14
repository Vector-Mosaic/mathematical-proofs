import LMBase
import TauCeti.Analysis.MellinTransform.UpperTail
import TauCeti.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Complex.Convex

/-!
# A polynomial bound for the principal character of level one

In the partial summation integral separate the main term t from
floor(t). The remainder has modulus at most one, and its integral is
holomorphic on the entire open right half-plane. This controls the
regularized function even at one and at arbitrary imaginary height.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter DirichletCharacter Finset MeasureTheory Asymptotics
open scoped Classical Topology Real

private def remFloor (t : ℝ) : ℂ := (⌊t⌋₊ : ℂ) - (t : ℂ)

private theorem remFloor_le (t : ℝ) (ht : t ∈ Set.Ioi (1 : ℝ)) : ‖remFloor t‖ ≤ 1 := by
  have ht' : 0 ≤ t := zero_le_one.trans (Set.mem_Ioi.mp ht).le
  rw [remFloor, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht'))]
  linarith [Nat.lt_floor_add_one t]

private def floorIntegral (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), remFloor t * (t : ℂ) ^ (-(s + 1))

private theorem floorIntegral_hol :
    DifferentiableOn ℂ floorIntegral {s : ℂ | 0 < s.re} := by
  apply TauCeti.differentiableOn_integral_mul_cpow_of_isBigO
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  simpa only [Real.rpow_zero, norm_one, mul_one] using remFloor_le t ht

private theorem zeta_floor_right {s : ℂ} (hs : 1 < s.re) :
    regL (1 : DirichletCharacter ℂ 1) s = s + (s - 1) * s * floorIntegral s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop]
      fun n => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp
  have hInt := TauCeti.LSeries.integrableOn_sum_mul_cpow_of_isBigO _ hO hs
  have hneg : (-s).re < -1 := by rw [neg_re]; linarith
  have he : floorIntegral s =
      (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) *
        (t : ℂ) ^ (-(s + 1))) - (s - 1)⁻¹ := by
    have hv : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s)) = (s - 1)⁻¹ := by
      rw [integral_Ioi_cpow_of_lt hneg zero_lt_one, ofReal_one, one_cpow,
        show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, one_div]
    rw [← hv, ← integral_sub hInt (integrableOn_Ioi_cpow_of_lt hneg zero_lt_one)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    simp only [remFloor, Pi.one_apply, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      sub_mul]
    simp
    nth_rw 1 [← cpow_one (t : ℂ)]
    rw [← cpow_add _ _ ht']
    congr 1
    ring
  rw [regL_of_ne_one _ hs1, LFunction_modOne_eq, ← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.mpr hs) hO, he]
  field_simp [sub_ne_zero.mpr hs1]
  ring

private theorem zeta_floor {s : ℂ} (hs : 0 < s.re) :
    regL (1 : DirichletCharacter ℂ 1) s = s + (s - 1) * s * floorIntegral s := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hL := (differentiable_regL (1 : DirichletCharacter ℂ 1)).differentiableOn.analyticOnNhd ho
  have hR : DifferentiableOn ℂ (fun z : ℂ => z + (z - 1) * z * floorIntegral z)
      {s : ℂ | 0 < s.re} :=
    differentiableOn_id.add (((differentiableOn_id.sub_const _).mul differentiableOn_id).mul
      floorIntegral_hol)
  refine hL.eqOn_of_preconnected_of_eventuallyEq (hR.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re})
    ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
  exact zeta_floor_right hz

theorem norm_regL_zeta {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖regL (1 : DirichletCharacter ℂ 1) s‖ ≤ 3 * (1 + ‖s‖) ^ 2 := by
  have ht : 0 < s.re := by linarith
  have hi : ‖floorIntegral s‖ ≤ 2 :=
    (TauCeti.norm_integral_mul_cpow_le_of_bound remFloor_le ht).trans
      ((div_le_iff₀ ht).mpr (by linarith))
  rw [zeta_floor ht]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h₁ : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
  calc
    _ ≤ ‖s‖ + (‖s‖ + 1) * ‖s‖ * 2 := by gcongr
    _ ≤ _ := by nlinarith [norm_nonneg s]

#print axioms norm_regL_zeta

end PrimeTwists.Moment
