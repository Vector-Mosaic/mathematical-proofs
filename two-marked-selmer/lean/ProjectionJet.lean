import ProjectionBasic
import OrbitFlags
import Bidegree

/-!
# The two-jet of the determinant projection

Translate the last two pairs of coordinates to the given affine lines.
The top left entry of the contracted matrix becomes the value of the
tensor, while its two neighbours become the last two first derivatives.
Both the determinant and its polarization are unchanged.
-/

noncomputable section
namespace TwoMarked.Projection
open Orbit QuarticGap Bidegree

def translated (z t : ℤ) (A : Orbit.Small ℤ) : Orbit.Small ℤ :=
  !![A 0 0 + z*A 1 0 + t*(A 0 1 + z*A 1 1), A 0 1 + z*A 1 1;
     A 1 0 + t*A 1 1, A 1 1]

def bil (A D : Orbit.Small ℤ) : ℤ :=
  A 0 0 * D 1 1 + D 0 0 * A 1 1 - A 0 1 * D 1 0 - D 0 1 * A 1 0

theorem det_translated (z t : ℤ) (A : Orbit.Small ℤ) :
    (translated z t A).det = A.det := by
  simp [translated, Matrix.det_fin_two]
  ring

theorem bil_translated (z t : ℤ) (A D : Orbit.Small ℤ) :
    bil (translated z t A) (translated z t D) = bil A D := by
  simp [translated, bil]
  ring

theorem front_dx (B : Mat ℤ) (x y : ℤ) :
    pairing (front B) (dxVec x y) = bil (slice B 1 x 1 y) (slice B 0 1 1 y) := by
  simp [pairing, dxVec, powers, Bidegree.deriv, Fintype.sum_prod_type, Fin.sum_univ_three, front,
    rowDet, S_apply, slice, unrow, row, coord, bil, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  ring

theorem front_dy (B : Mat ℤ) (x y : ℤ) :
    pairing (front B) (dyVec x y) = bil (slice B 1 x 1 y) (slice B 1 x 0 1) := by
  simp [pairing, dyVec, powers, Bidegree.deriv, Fintype.sum_prod_type, Fin.sum_univ_three, front,
    rowDet, S_apply, slice, unrow, row, coord, bil, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  ring

theorem translated_zero (B : Mat ℤ) (a b c d z t : ℤ) :
    translated z t (slice B a b c d) 0 0 =
      Flags.eval (pack B) ![![a,b],![c,d],![1,z],![1,t]] := by
  simp [eval_pack, translated, slice, unrow, row, coord, hi, lo, Matrix.vecMul,
    dotProduct, Fin.sum_univ_four]
  ring

theorem translated_z (B : Mat ℤ) (x y z t : ℤ) :
    translated z t (slice B 1 x 1 y) 1 0 =
      Flags.eval (pack B) ![![1,x],![1,y],![0,1],![1,t]] := by
  simp [eval_pack, translated, slice, unrow, row, coord, hi, lo, Matrix.vecMul,
    dotProduct, Fin.sum_univ_four]
  ring

theorem translated_t (B : Mat ℤ) (x y z t : ℤ) :
    translated z t (slice B 1 x 1 y) 0 1 =
      Flags.eval (pack B) ![![1,x],![1,y],![1,z],![0,1]] := by
  simp [eval_pack, translated, slice, unrow, row, coord, hi, lo, Matrix.vecMul,
    dotProduct, Fin.sum_univ_four]
  ring

theorem front_jet {B : Mat ℤ} {p : ℕ} (x y z t : ℤ)
    (h : (p:ℤ)^2 ∣ Flags.eval (pack B) ![![1,x],![1,y],![1,z],![1,t]])
    (hx : (p:ℤ) ∣ Flags.eval (pack B) ![![0,1],![1,y],![1,z],![1,t]])
    (hy : (p:ℤ) ∣ Flags.eval (pack B) ![![1,x],![0,1],![1,z],![1,t]])
    (hz : (p:ℤ) ∣ Flags.eval (pack B) ![![1,x],![1,y],![0,1],![1,t]])
    (ht : (p:ℤ) ∣ Flags.eval (pack B) ![![1,x],![1,y],![1,z],![0,1]]) :
    jet p x y (front B) := by
  rw [← translated_zero] at h hx hy
  rw [← translated_z B x y z] at hz
  rw [← translated_t B x y z t] at ht
  have h' : (p : ℤ) ∣ translated z t (slice B 1 x 1 y) 0 0 :=
    dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) h
  have hb (D : Orbit.Small ℤ) (hd : (p:ℤ) ∣ translated z t D 0 0) :
      (p:ℤ) ∣ bil (slice B 1 x 1 y) D := by
    rw [← bil_translated z t, bil]
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_left h' _) (dvd_mul_of_dvd_left hd _))
      (dvd_mul_of_dvd_left ht _)) (dvd_mul_of_dvd_right hz _)
  refine ⟨?_, (front_dx B x y).symm ▸ hb _ hx, (front_dy B x y).symm ▸ hb _ hy⟩
  have hd : pairing (front B) (valVec x y) = (slice B 1 x 1 y).det := front_eval B x y
  rw [hd, ← det_translated z t, Matrix.det_fin_two]
  apply dvd_sub (dvd_mul_of_dvd_left h _)
  rw [sq]
  exact mul_dvd_mul ht hz

end TwoMarked.Projection

