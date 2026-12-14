import ECMassRegion
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Measure
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Real volume of the degree ellipsoid

The polar form is twice the degree. Factoring its matrix as MᵀM carries
the region to a Euclidean ball of radius √2. The determinant supplies
the volume scale and convexity gives the null boundary in every dimension.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Mass
open MeasureTheory Matrix Metric
open scoped Real

variable {d : ℕ}

open scoped MatrixOrder in
private theorem factor (A : Matrix (Fin d) (Fin d) ℤ) (hp : (realGram A).PosDef) :
    ∃ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ * M = realGram A ∧ M.det ≠ 0 ∧
      |M.det| = √(realGram A).det := by
  let M := CFC.sqrt (realGram A)
  have hs : M.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have he : Mᵀ * M = realGram A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hs.eq, ← sq]
    exact CFC.sq_sqrt _ hp.posSemidef.nonneg
  have hd : M.det ^ 2 = (realGram A).det := by rw [← he, det_mul, det_transpose, sq]
  refine ⟨M, he, ?_, by rw [← hd, Real.sqrt_sq_eq_abs]⟩
  exact fun h => hp.det_pos.ne' (by rw [← hd, h, sq, zero_mul])

private theorem region_eq (A : Matrix (Fin d) (Fin d) ℤ) {M : Matrix (Fin d) (Fin d) ℝ}
    (h : Mᵀ * M = realGram A) :
    region A = (Matrix.toLin' M) ⁻¹' (WithLp.toLp 2 ⁻¹'
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (√2)) := by
  ext x
  simp only [region, Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply,
    mem_closedBall, dist_zero_right]
  rw [Real.le_sqrt (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
    ← h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, sq]

/-- The region is bounded, measurable and has null boundary, including in dimension zero. -/
theorem region_data (A : Matrix (Fin d) (Fin d) ℤ) (hp : (realGram A).PosDef) :
    Bornology.IsBounded (region A) ∧ MeasurableSet (region A) ∧ volume (frontier (region A)) = 0 := by
  obtain ⟨M, he, hinv, _⟩ := factor A hp
  let e := M.toLinearEquiv' (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hinv))
  let g := e.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let S := closedBall (0 : EuclideanSpace ℝ (Fin d)) (√2)
  have hS : region A = g ⁻¹' S := region_eq A he
  have hc : IsCompact (region A) := by
    rw [hS]
    exact g.toContinuousLinearEquiv.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  refine ⟨hc.isBounded, hc.isClosed.measurableSet, Convex.addHaar_frontier volume ?_⟩
  rw [hS]
  exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) (√2)).linear_preimage g.toLinearMap

/-- The four-dimensional degree ellipsoid has the indicated Lebesgue volume. -/
theorem volume_four (A : Matrix (Fin 4) (Fin 4) ℤ) (hp : (realGram A).PosDef) :
    volume.real (region A) = 2 * Real.pi^2 / Real.sqrt (realGram A).det := by
  obtain ⟨M, he, hinv, hd⟩ := factor A hp
  have hn : LinearMap.det (Matrix.toLin' M) ≠ 0 := by rwa [LinearMap.det_toLin']
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by simp
  rw [measureReal_def, region_eq A he, Measure.addHaar_preimage_linearMap volume hn,
    (PiLp.volume_preserving_toLp (Fin 4)).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even hdim, LinearMap.det_toLin', abs_inv, hd, hdim,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  rw [pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num [Nat.factorial]
  ring

#print axioms region_data
#print axioms volume_four
end PrimeTwists.Elliptic.Mass
