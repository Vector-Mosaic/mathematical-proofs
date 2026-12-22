import SingularFlagsSupport

/-! The scalar of the discriminant differential and its invariance. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap

variable {K : Type} [Field K]

def rescale (c : K) : DualNumber K →+* DualNumber K where
  toFun x := ⟨x.fst, c*x.snd⟩
  map_one' := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact mul_zero c
  map_zero' := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact mul_zero c
  map_add' := by
    intro x y
    apply TrivSqZeroExt.ext
    · rfl
    · exact mul_add c x.snd y.snd
  map_mul' := by
    intro x y
    apply TrivSqZeroExt.ext
    · rfl
    · change c*(x.fst*y.snd+x.snd*y.fst) = x.fst*(c*y.snd)+(c*x.snd)*y.fst
      ring

theorem tangent_smul (c : K) (B D : Mat K) : tangent B (c • D) = c * tangent B D := by
  have he : (rescale c).mapMatrix (jet B D) = jet B (c • D) := rfl
  rw [tangent, ← he, ← map_delta]
  rfl

theorem tangent_supported {B : Mat K} (h : Aligned B) (D : Mat K) :
    tangent B D = D 0 0 * tangent B (Matrix.single 0 0 1) := by
  rw [← tangent_smul]
  exact supported h (by simp)

theorem constant_nonzero {B : Mat K} (h : Aligned B) (hs : Smooth B) :
    tangent B (Matrix.single 0 0 1) ≠ 0 := by
  obtain ⟨D,hD⟩ := hs.2
  rw [tangent_supported h] at hD
  exact right_ne_zero_of_mul hD

open Polynomial in
theorem tangent_transform_of_factor {g : Fin 4 → Orbit.Small K} (hg : Orbit.factor g = 1)
    (B D : Mat K) : tangent (transform g B) (transform g D) = tangent B D := by
  let Gm := fun i => (Polynomial.C : K →+* K[X]).mapMatrix (g i)
  have hline : line (transform g B) (transform g D) = transform Gm (line B D) := by
    simp only [line, map_transform]
    simp only [transform, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Gm]
  have hf : Orbit.factor Gm = 1 := by
    unfold Gm
    rw [← map_factor, hg, map_one]
  rw [tangent_eq, tangent_eq]
  change (delta (line (transform g B) (transform g D))).derivative.eval 0 =
    (delta (line B D)).derivative.eval 0
  rw [hline, delta_transform, hf, one_pow, one_mul]

theorem smooth_transform_of_factor {g : Fin 4 → Orbit.Small K} (hg : Orbit.factor g = 1)
    {B : Mat K} (h : Smooth B) : Smooth (transform g B) := by
  obtain ⟨D,hD⟩ := h.2
  exact ⟨by rw [delta_transform, h.1, mul_zero], transform g D,
    by rwa [tangent_transform_of_factor hg]⟩

theorem tangent_transform {g : Fin 4 → Orbit.Small K} (hg : ∀ i, (g i).det = 1)
    (B D : Mat K) : tangent (transform g B) (transform g D) = tangent B D :=
  tangent_transform_of_factor (factor_one hg) B D

theorem smooth_transform {g : Fin 4 → Orbit.Small K} (hg : ∀ i, (g i).det = 1)
    {B : Mat K} (h : Smooth B) : Smooth (transform g B) :=
  smooth_transform_of_factor (factor_one hg) h

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.smooth_transform
#print axioms TwoMarked.SingularFlags.constant_nonzero
