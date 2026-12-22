import JacobianExtension

/-!
# Regularity over the ground field

A right inverse over an extension descends by applying a scalar-valued
linear functional which splits the algebra map. No rationality assumption
on the chosen geometric conjugator is made.
-/
open Matrix
noncomputable section
namespace TwoMarked.Jacobian
open Orbit

variable {K L : Type} [NontriviallyNormedField K] [CompleteSpace K]
  [NontriviallyNormedField L] [NormedAlgebra K L]

def Regular (B : Mat K) : Prop :=
  (∀ W : Fin 4 → Mat K, (jac B W).det = 48 * (projection B * rows W).det) ∧
  ∃ R : Y K →L[K] V K, ∀ y, dp (pack B) (R y) = y

theorem projection_map (B : Mat K) :
    (projection B).map (algebraMap K L) = projection (B.map (algebraMap K L)) := by
  ext i t
  let W : Fin 4 → Mat K := fun _ => pack.symm (Pi.single t 1)
  have e := congrArg (fun M : Mat L => M i 0) (proj_map (L := L) B W)
  have h (s : Col) : W 0 (row (col.symm s)).1 (row (col.symm s)).2 =
      if s = t then 1 else 0 := by
    change (pack (pack.symm (Pi.single t (1 : K)))) s = _
    rw [LinearEquiv.apply_symm_apply,Pi.single_apply]
  simpa [Matrix.mul_apply,rows,h, apply_ite (algebraMap K L),mul_ite] using e

theorem right_of_extension (B : Mat K) (R : Matrix Col (Fin 4) L)
    (h : projection (B.map (algebraMap K L)) * R = 1) :
    ∃ Q : Y K →L[K] V K, ∀ y, dp (pack B) (Q y) = y := by
  rw [← projection_map] at h
  obtain ⟨f,hf⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have h₁ : f 1 = 1 := by
    simpa using LinearMap.congr_fun hf 1
  have hf' (a : K) (b : L) : f (algebraMap K L a * b) = a * f b := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  have hr : projection B * R.map f = 1 := by
    ext i j
    have e := congrArg (fun M : Mat L => f (M i j)) h
    simpa [Matrix.mul_apply,Matrix.one_apply,map_sum,hf',apply_ite f,h₁] using e
  refine ⟨(R.map f).toLin'.toContinuousLinearMap, fun y => ?_⟩
  have he := congrArg (fun M : Mat K => M *ᵥ y) hr
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec,projection,LinearMap.toMatrix'_mulVec] at he
  exact he

theorem regular_of_geometric [CharZero L] (B : Mat K)
    {g : Fin 4 → Orbit.Small L} (h : factor g = 1)
    {a b r s : L} (e : B.map (algebraMap K L) = transform g (B0 a b r s)) :
    Regular B := by
  refine ⟨fun W => det_descent B W h e, right_of_extension B (rows (transform g ∘ base)) ?_⟩
  rw [e,proj_section h]

theorem regular_real (B : Mat ℝ) {g : Fin 4 → Orbit.Small ℂ} (h : factor g = 1)
    {a b r s : ℂ} (e : B.map (algebraMap ℝ ℂ) = transform g (B0 a b r s)) :
    Regular B := regular_of_geometric B h e

theorem regular_padic {p : ℕ} [Fact p.Prime] (B : Mat ℚ_[p])
    {g : Fin 4 → Orbit.Small (AlgebraicClosure ℚ_[p])} (h : factor g = 1)
    {a b r s : AlgebraicClosure ℚ_[p]}
    (e : B.map (algebraMap ℚ_[p] _) = transform g (B0 a b r s)) :
    Regular B := by
  let _ := spectralNorm.nontriviallyNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  let _ := spectralNorm.normedAlgebra ℚ_[p] (AlgebraicClosure ℚ_[p])
  exact regular_of_geometric B h e

end TwoMarked.Jacobian
#print axioms TwoMarked.Jacobian.regular_real
#print axioms TwoMarked.Jacobian.regular_padic
