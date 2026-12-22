import IncidenceGeometric
import Mathlib

/-! # Diagonal congruence for a rescaled adapted pair

For an adapted coordinate with the original vector used in positions
I, scaling both basis vectors multiplies the coefficient by the common
product of the complementary scales and the ratios indexed by I. Thus
the bordered determinant still vanishes after rescaling. -/

noncomputable section
namespace TwoMarked.Incidence.Geometric
open Finset Matrix
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  (B : Fin 16 → R) (v w : Frame K) (c d : Fin 4 → K)

theorem coeff_compl_scale (hd : ∀ i, d i ≠ 0) (I : Finset (Fin 4)) :
    coeff B (fun i j => c i * v i j) (fun i j => d i * w i j) Iᶜ =
      (∏ i, d i) * (∏ i ∈ I, c i / d i) * coeff B v w Iᶜ := by
  have he : select (fun i j => c i * v i j) (fun i j => d i * w i j) Iᶜ =
      fun i j => (d i * if i ∈ I then c i / d i else 1) * select v w Iᶜ i j := by
    funext i j
    by_cases hi : i ∈ I
    · simp [select,hi]
      exact Or.inl (by field_simp [hd])
    · simp [select,hi]
  unfold coeff
  rw [he,value_scale,prod_mul_distrib,prod_ite_mem,univ_inter]

theorem hollow_scale (hd : ∀ i, d i ≠ 0) (i j : Fin 4) :
    M B (fun i j => c i * v i j) (fun i j => d i * w i j) i j =
      (∏ k, d k) * (c i / d i * (c j / d j)) * M B v w i j := by
  by_cases hij : i = j
  · simp [hij]
  · simp only [M,Matrix.of_apply,ite_eq_right hij,coeff_compl_scale B v w c d hd,
      prod_pair hij]

def diagRatio : Fin 5 → K :=
  Fin.lastCases (motive := fun _ => K) 1 (fun i => c i / d i)

theorem border_scale (hd : ∀ i, d i ≠ 0) :
    border B (fun i j => c i * v i j) (fun i j => d i * w i j) =
      (∏ i, d i) • (diagonal (diagRatio c d) * border B v w * diagonal (diagRatio c d)) := by
  ext i j
  rw [Matrix.smul_apply,mul_diagonal,diagonal_mul,smul_eq_mul]
  refine Fin.lastCases ?_ (fun k => ?_) i <;>
    refine Fin.lastCases ?_ (fun l => ?_) j <;>
    simp only [border_cast_cast,border_cast_last,border_last_cast,border_last_last,
      diagRatio,Fin.lastCases_last,Fin.lastCases_castSucc,hollow_scale B v w c d hd,
      n,t,value_scale,coeff_compl_scale B v w c d hd,prod_singleton] <;> ring

theorem L_scale_zero (hd : ∀ i, d i ≠ 0) (hL : L B v w = 0) :
    L B (fun i j => c i * v i j) (fun i j => d i * w i j) = 0 := by
  unfold L at *
  rw [border_scale B v w c d hd,det_smul,det_mul,det_mul,hL]
  simp

end TwoMarked.Incidence.Geometric
