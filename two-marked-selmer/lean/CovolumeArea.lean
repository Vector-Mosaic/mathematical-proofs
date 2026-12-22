import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Modular

/-!
# Area of the modular domain

Both the closed and open domains have area π/3 for the hyperbolic volume
on the upper half-plane. A vertical line above x contributes
`∫_{√(1-x²)}^∞ dy/y² = 1/√(1-x²)`. Integrating gives the variation of
arcsin from −1/2 to 1/2.
-/
noncomputable section
open MeasureTheory Set Real UpperHalfPlane
open scoped ENNReal Modular
namespace TwoMarked.Covolume

def foot (x : ℝ) := √(1 - x^2)

theorem foot_pos {x : ℝ} (hx : x ∈ Icc (-(1/2:ℝ)) (1/2)) : 0 < foot x := by
  apply Real.sqrt_pos_of_pos
  nlinarith [hx.1, hx.2]

theorem horizontal_integral :
    (∫⁻ x : ℝ in Ioc (-(1/2:ℝ)) (1/2), ENNReal.ofReal (1 / foot x)) =
      ENNReal.ofReal (π/3) := by
  have hab : -(1/2:ℝ) ≤ 1/2 := by norm_num
  have hc : ContinuousOn (fun x => 1 / foot x) (uIcc (-(1/2:ℝ)) (1/2)) := by
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (by fun_prop) fun _ hx => (foot_pos hx).ne'
  have hi : IntervalIntegrable (fun x => 1 / foot x) volume (-(1/2:ℝ)) (1/2) :=
    hc.intervalIntegrable
  have ha : arcsin (1/2) = π/6 := by
    rw [← sin_pi_div_six, arcsin_sin] <;> linarith [pi_pos]
  have hd : ∀ x ∈ uIcc (-(1/2:ℝ)) (1/2), HasDerivAt arcsin (1 / foot x) x := by
    rw [uIcc_of_le hab]
    intro x hx
    exact hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])
  have hb : 0 ≤ᵐ[volume.restrict (Ioc (-(1/2:ℝ)) (1/2))] fun x => 1 / foot x :=
    Filter.Eventually.of_forall fun x => by change 0 ≤ 1 / foot x; unfold foot; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hb, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, arcsin_neg, ha]
  congr 1
  ring

def density (y : ℝ) : ℝ≥0∞ := ↑((1 / ‖y‖₊) ^ 2 : NNReal)

theorem vertical_integral {c : ℝ} (hc : 0 < c) :
    (∫⁻ y in Ioi c, density y) = ENNReal.ofReal (1/c) := by
  let f := fun y : ℝ => y^(-2:ℝ)
  have hh : (-2:ℝ) < -1 := by norm_num
  have hf : ∫ y in Ioi c, f y = 1/c := by
    rw [integral_Ioi_rpow_of_lt hh hc]
    norm_num [Real.rpow_neg hc.le, show (-2:ℝ)+1 = -1 by norm_num, one_div]
  have he : EqOn density (fun y => ENNReal.ofReal (f y)) (Ioi c) := by
    intro y hy
    have hy' := hc.trans hy
    change density y = ENNReal.ofReal (y^(-2:ℝ))
    rw [density, ENNReal.coe_nnreal_eq,
      Real.rpow_neg hy'.le, Real.nnNorm_of_nonneg hy'.le]
    congr 1
    norm_num
  have hn : 0 ≤ᵐ[volume.restrict (Ioi c)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.rpow_nonneg (hc.trans hx).le _
  rw [setLIntegral_congr_fun measurableSet_Ioi he, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt hh hc) hn, hf]

theorem area_slices {S : Set ℍ} (hS : MeasurableSet S) :
    volume S = ∫⁻ x : ℝ, ∫⁻ y : ℝ in
      {y : ℝ | (x,y) ∈ Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' S)},
        density y := by
  let T := Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' S)
  have hT : MeasurableSet T := Complex.measurableEquivRealProd.measurableSet_image.mpr
    (measurableEmbedding_coe.measurableSet_image.mpr hS)
  have hmeas : Measurable (fun xy : ℝ × ℝ => density xy.2) := by
    unfold density
    fun_prop
  rw [UpperHalfPlane.volume_eq_lintegral]
  refine (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun xy => density xy.2) (UpperHalfPlane.coe '' S)).trans ?_
  rw [← lintegral_indicator hT, Measure.volume_eq_prod, lintegral_prod _ (hmeas.indicator hT).aemeasurable]
  apply lintegral_congr
  intro x
  have hxy : MeasurableSet {y : ℝ | (x,y) ∈ T} :=
    hT.preimage ((measurable_const (a:=x)).prodMk measurable_id)
  change _ = ∫⁻ y in {y : ℝ | (x,y) ∈ T}, density y
  rw [← lintegral_indicator hxy]
  rfl

theorem strip (x y : ℝ) :
    (x,y) ∈ Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' 𝒟) ↔
    x ∈ Icc (-(1/2:ℝ)) (1/2) ∧ y ∈ Ici (foot x) := by
  rw [Set.image_image]
  constructor
  · rintro ⟨z, hz, h⟩
    change (z.re,z.im) = (x,y) at h
    rw [Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    refine ⟨abs_le.mp hz.2, show foot z.re ≤ z.im from ?_⟩
    rw [foot, Real.sqrt_le_iff]
    have hsq := hz.1
    rw [Complex.normSq_apply] at hsq
    exact ⟨z.im_pos.le, by simp only [coe_re, coe_im] at hsq; nlinarith⟩
  · rintro ⟨hx,hy⟩
    have h : 0 < y := (foot_pos hx).trans_le hy
    have he : 1 - x^2 ≤ y^2 := (Real.sqrt_le_iff.mp (show foot x ≤ y from hy)).2
    refine ⟨⟨⟨x,y⟩,h⟩, ?_,rfl⟩
    change 1 ≤ Complex.normSq ⟨x,y⟩ ∧ |x| ≤ _
    rw [Complex.normSq_apply]
    exact ⟨by change 1 ≤ x * x + y * y; nlinarith, abs_le.mpr hx⟩

theorem open_strip (x y : ℝ) :
    (x,y) ∈ Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' 𝒟ᵒ) ↔
    x ∈ Ioo (-(1/2:ℝ)) (1/2) ∧ y ∈ Ioi (foot x) := by
  rw [Set.image_image]
  constructor
  · rintro ⟨z, hz, h⟩
    change (z.re,z.im) = (x,y) at h
    rw [Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    refine ⟨abs_lt.mp hz.2, show foot z.re < z.im from ?_⟩
    rw [foot, Real.sqrt_lt' z.im_pos]
    have hsq := hz.1
    rw [Complex.normSq_apply] at hsq
    simp only [coe_re, coe_im] at hsq
    nlinarith
  · rintro ⟨hx,hy⟩
    have h : 0 < y := (foot_pos (Ioo_subset_Icc_self hx)).trans hy
    have he : 1 - x^2 < y^2 := (Real.sqrt_lt' h).mp hy
    refine ⟨⟨⟨x,y⟩,h⟩, ?_,rfl⟩
    change 1 < Complex.normSq ⟨x,y⟩ ∧ |x| < _
    rw [Complex.normSq_apply]
    exact ⟨by change 1 < x * x + y * y; nlinarith, abs_lt.mpr hx⟩
theorem area_closed : volume 𝒟 = ENNReal.ofReal (π / 3) := by
  rw [area_slices ModularGroup.isClosed_fd.measurableSet, ← horizontal_integral,
    restrict_Ioc_eq_restrict_Icc, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  simp only [strip]
  by_cases hx : x ∈ Icc (-(1/2:ℝ)) (1/2)
  · simp only [hx, true_and, Set.ofPred_mem_eq, indicator_of_mem]
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact vertical_integral (foot_pos hx)
  · rw [indicator_of_notMem hx]
    simp only [hx, false_and]
    simp

theorem area_open : volume 𝒟ᵒ = ENNReal.ofReal (π / 3) := by
  rw [area_slices ModularGroup.isOpen_fdo.measurableSet, ← horizontal_integral,
    ← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  simp only [open_strip]
  by_cases hx : x ∈ Ioo (-(1/2:ℝ)) (1/2)
  · simp only [hx, true_and, Set.ofPred_mem_eq, indicator_of_mem]
    exact vertical_integral (foot_pos (Ioo_subset_Icc_self hx))
  · rw [indicator_of_notMem hx]
    simp only [hx, false_and]
    simp

theorem area_boundary : volume (𝒟 \ 𝒟ᵒ) = 0 := by
  rw [measure_sdiff ModularGroup.fdo_subset_fd
    ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet
    (by rw [area_open]; exact ENNReal.ofReal_ne_top), area_closed, area_open, tsub_self]

end TwoMarked.Covolume
#print axioms TwoMarked.Covolume.area_closed
#print axioms TwoMarked.Covolume.area_boundary
