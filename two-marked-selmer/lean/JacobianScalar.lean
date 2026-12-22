import JacobianBall

/-! # Haar change of variables for multiplication in ℚₚ -/
open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian.PadicVolume
variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]

theorem map_inv_small {a : ℚ_[p]} (h : a ≠ 0) (ha : ‖a‖ ≤ 1) :
    μ.map (a⁻¹ * ·) = ENNReal.ofReal ‖a‖ • μ := by
  let e := Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero h)
  have hm : (μ.map (a⁻¹ * ·)).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map μ (AddMonoidHom.mulLeft a⁻¹) e.continuous e.surjective
      e.isClosedEmbedding.tendsto_cocompact
  have h' : (a⁻¹ * ·) ⁻¹' closedBall (0 : ℚ_[p]) 1 = closedBall 0 ‖a‖ := by
    ext x
    simp only [mem_preimage,mem_closedBall,dist_zero_right,norm_mul,norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr h),mul_one]
  have he : ‖a‖ = radius p a.valuation.toNat := by
    rw [radius,Int.toNat_of_nonneg ((Padic.norm_le_one_iff_val_nonneg a).mp ha)]
    exact Padic.norm_eq_zpow_neg_valuation h
  have u : (μ.map (a⁻¹ * ·)) (unit p) = ENNReal.ofReal ‖a‖ * μ (unit p) := by
    change (μ.map (a⁻¹ * ·)) (closedBall 0 1) = _ * μ (closedBall 0 1)
    rw [Measure.map_apply (by fun_prop) measurableSet_closedBall,h',he,volume]
  rw [Measure.addHaarMeasure_unique (μ.map (a⁻¹ * ·)) (unit p),u,mul_smul,
    ← Measure.addHaarMeasure_unique μ (unit p)]

theorem map_inv {a : ℚ_[p]} (ha : a ≠ 0) :
    μ.map (a⁻¹ * ·) = ENNReal.ofReal ‖a‖ • μ := by
  by_cases h : ‖a‖ ≤ 1
  · exact map_inv_small μ ha h
  have h' : ‖a⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)
  have hμ := map_inv_small μ (inv_ne_zero ha) h'
  rw [inv_inv] at hμ
  have e : (fun x : ℚ_[p] => a⁻¹ * x) ∘ (a * ·) = id := by
    funext x
    exact inv_mul_cancel_left₀ ha _
  have hm : Measurable (a⁻¹ * ·) := by fun_prop
  have res : (μ.map (a * ·)).map (a⁻¹ * ·) = μ := by
    rw [Measure.map_map hm (by fun_prop),e,Measure.map_id]
  rw [hμ,Measure.map_smul _ hm.aemeasurable] at res
  calc
    _ = ENNReal.ofReal ‖a‖ • ENNReal.ofReal ‖a⁻¹‖ • μ.map (a⁻¹ * ·) := by
      rw [smul_smul,← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul,mul_inv_cancel₀ ha,
        norm_one,ENNReal.ofReal_one,one_smul]
    _ = _ := by rw [res]

theorem map_mul {a : ℚ_[p]} (ha : a ≠ 0) :
    μ.map (a * ·) = ENNReal.ofReal ‖a⁻¹‖ • μ := by
  simpa only [inv_inv] using map_inv μ (inv_ne_zero ha)

end TwoMarked.Jacobian.PadicVolume
