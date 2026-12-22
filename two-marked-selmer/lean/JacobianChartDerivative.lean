import JacobianSmooth
import JacobianChart

/-!
# An explicit local parameter on SL₂

The right-trivialized differential in the fixed Lie basis has determinant 1.
This holds throughout the chart, also at the dyadic place.
-/
open Matrix Filter Topology
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

section Field
variable {K : Type} [Field K]

def column (z : Fin 3 → K) (j : Fin 3) : Orbit.Small K :=
  ∑ i, frame z i j • gen i

def slope (z w : Fin 3 → K) : Orbit.Small K :=
  !![w 0, w 0 * z 1 + (1 + z 0) * w 1;
     w 2, -w 0 / (1+z 0)^2 + (w 1 * z 2 + z 1 * w 2)]

theorem frame_mul {z : Fin 3 → K} (h : 1 + z 0 ≠ 0) (j : Fin 3) :
    column z j * chart z = slope z (Pi.single j 1) := by
  ext x y
  fin_cases j <;> fin_cases x <;> fin_cases y <;>
    simp [column,frame,gen,chart,slope,Matrix.mul_apply,Fin.sum_univ_two,
      Fin.sum_univ_three] <;> field_simp <;> ring

abbrev SmallVec (K : Type) := Fin 2 → Fin 2 → K

def unsmall : Orbit.Small K ≃ₗ[K] SmallVec K := (Matrix.ofLinearEquiv K).symm

def inSlot (B : Mat K) (i : Fin 4) (A : Orbit.Small K) : SmallVec K →ₗ[K] V K :=
  pack.toLinearMap.comp ((slotMap B i).comp
    ((LinearMap.mulRight K A⁻¹).comp unsmall.symm.toLinearMap))

theorem change_slot {g : Fin 4 → Orbit.Small K} (B : Mat K) {i : Fin 4} (h : (g i).det ≠ 0)
    (U : Orbit.Small K) :
    pack (transform (Function.update g i U) B) =
      inSlot (transform g B) i (g i) (unsmall U) := by
  change _ = pack (slot _ _ (U * (g i)⁻¹))
  rw [slot_action,← transform_mul]
  congr 2
  ext j : 1
  by_cases e : j = i
  · subst j
    simp [active,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
  · simp [active,e]

end Field

variable {K : Type} [NontriviallyNormedField K]

theorem deriv_chart {z : Fin 3 → K} (h : 1 + z 0 ≠ 0) (w : Fin 3 → K) :
    HasDerivAt (fun t : K => unsmall (chart (z+t • w))) (unsmall (slope z w)) 0 := by
  have q (i : Fin 3) := hasDerivAt_pi.mp (deriv_line (K := K) z w) i
  have a := (q 0).const_add 1
  have e : 1 + (z + (0 : K) • w) 0 ≠ 0 := by simpa using h
  refine hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mpr fun j => ?_)
  fin_cases i <;> fin_cases j
  · exact a
  · simpa only [zero_smul,add_zero] using! a.fun_mul (q 1)
  · exact q 2
  · simpa only [zero_smul,add_zero] using! (a.inv e).add ((q 1).fun_mul (q 2))

variable [CompleteSpace K]

theorem deriv_slot_chart {z : Fin 3 → K} (h : 1 + z 0 ≠ 0) (B : Mat K)
    {g : Fin 4 → Orbit.Small K} {i : Fin 4} (hg : g i = chart z) (j : Fin 3) :
    HasDerivAt (fun t : K => pack (transform
      (Function.update g i (chart (z+t • Pi.single j 1))) B))
      (pack (slot (transform g B) i (column z j))) 0 := by
  have hd : (g i).det ≠ 0 := by rw [hg,chart_det h]; exact one_ne_zero
  simp_rw [change_slot B hd]
  let F := (inSlot (transform g B) i (g i)).toContinuousLinearMap
  have ht := F.hasFDerivAt.comp_hasDerivAt 0 (deriv_chart h (Pi.single j 1))
  rw [← frame_mul h,← hg] at ht
  have e : F (unsmall (column z j * g i)) = pack (slot (transform g B) i (column z j)) := by
    change pack (slot _ _ (column z j * g i * (g i)⁻¹)) = _
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.mul_one]
  rw [e] at ht
  exact ht

end TwoMarked.Jacobian
