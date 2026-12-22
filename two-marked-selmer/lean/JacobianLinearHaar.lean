import JacobianScalar

/-!
# Haar change of variables over a finite p-adic coordinate space

Apply elementary matrices. The diagonal case uses the normalization derived
from the residue balls. For a shear, condition on every coordinate except
the one being translated. This is the argument of the real case in
Mathlib.MeasureTheory.Measure.Lebesgue.Basic.
-/

open Matrix MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace TwoMarked.Jacobian.PadicVolume

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
  {I : Type} [Fintype I] [DecidableEq I]

abbrev box (I : Type) [Fintype I] := Measure.pi (fun _ : I => μ)

theorem map_diagonal (d : I → ℚ_[p]) (hd : (Matrix.diagonal d).det ≠ 0) :
    (box μ I).map (Matrix.diagonal d).toLin' =
      ENNReal.ofReal ‖((Matrix.diagonal d).det)⁻¹‖ • box μ I := by
  have n (i : I) : d i ≠ 0 := Finset.prod_ne_zero_iff.mp
    (by rwa [Matrix.det_diagonal] at hd) i (Finset.mem_univ _)
  let f (i : I) (x : ℚ_[p]) := d i * x
  have sf (i : I) : SigmaFinite (μ.map (f i)) := by
    dsimp only [f]
    rw [map_mul μ (n i)]
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
    change SigmaFinite (‖(d i)⁻¹‖₊ • μ)
    infer_instance
  have e : ⇑(Matrix.diagonal d).toLin' = fun x i => f i (x i) := by
    ext x i
    exact Matrix.mulVec_diagonal d x i
  rw [e,Measure.pi_map_pi (f := f) (fun _ => by unfold f; fun_prop),
    Matrix.det_diagonal,← Finset.prod_inv_distrib,norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  refine Measure.pi_eq (fun s _ => ?_)
  rw [_root_.smul_apply,smul_eq_mul,Measure.pi_pi,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [f,map_mul μ (n i),_root_.smul_apply,smul_eq_mul]

theorem map_shear (u : TransvectionStruct I ℚ_[p]) :
    (box μ I).map u.toMatrix.toLin' = box μ I := by
  have ht : Measurable u.toMatrix.toLin' := u.toMatrix.toLin'.continuous_of_finiteDimensional.measurable
  ext s hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    lintegral_map (measurable_one.indicator hs) ht]
  refine lintegral_eq_of_lmarginal_eq {u.i} ((measurable_one.indicator hs).comp ht)
    (measurable_one.indicator hs) ?_
  simp_rw [lmarginal_singleton]
  funext x
  obtain ⟨i,j,h,c⟩ := u
  simp [transvection,single_mulVec,h.symm,←Function.update_add,
    lintegral_add_right_eq_self (fun t => indicator s 1 (Function.update x i t))]

theorem map_matrix (M : Matrix I I ℚ_[p]) (h : M.det ≠ 0) :
    (box μ I).map M.toLin' = ENNReal.ofReal ‖M.det⁻¹‖ • box μ I := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M h
  · exact map_diagonal μ
  · intro u
    simp [map_shear]
  · intro A B _ _ hA hB
    have a := A.toLin'.continuous_of_finiteDimensional.measurable
    have b := B.toLin'.continuous_of_finiteDimensional.measurable
    rw [Matrix.toLin'_mul,LinearMap.coe_comp,← Measure.map_map a b,hB,
      Measure.map_smul _ a.aemeasurable,hA,smul_smul,← ENNReal.ofReal_mul (norm_nonneg _),
      ← norm_mul,det_mul,_root_.mul_inv_rev]

theorem map_linear (f : (I → ℚ_[p]) →ₗ[ℚ_[p]] I → ℚ_[p]) (h : LinearMap.det f ≠ 0) :
    (box μ I).map f = ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • box μ I := by
  simpa only [Matrix.toLin'_toMatrix',LinearMap.det_toMatrix'] using
    map_matrix μ (LinearMap.toMatrix' f) (by rwa [LinearMap.det_toMatrix'])

end TwoMarked.Jacobian.PadicVolume
