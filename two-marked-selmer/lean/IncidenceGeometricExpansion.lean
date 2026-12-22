import IncidenceGeometric

/-! Expansion in adapted coordinates. No independence of the two
columns is needed until we recover the input coordinates. -/
noncomputable section
namespace TwoMarked.Incidence.Geometric
open Finset
open scoped Classical
variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
variable (B : Fin 16 → R) (v w : Frame K)

theorem prod_select (I : Finset (Fin 4)) (a : Fin 4 → Fin 2) :
    (∏ i, select v w I i (a i)) = (∏ i ∈ I, w i (a i)) * ∏ i ∈ Iᶜ, v i (a i) := by
  rw [← prod_mul_prod_compl I]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [select,hi]
  · exact prod_congr rfl fun i hi => by simp [select,mem_compl.mp hi]

theorem expansion (c d : Fin 4 → K) :
    value B (fun i j => c i * v i j + d i * w i j) =
      ∑ I ∈ (univ : Finset (Fin 4)).powerset,
        coeff B v w I * (∏ i ∈ I, d i) * ∏ i ∈ Iᶜ, c i := by
  simp only [coeff,value,Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin 4)).powerset)]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [add_comm (c _ * _)]
  rw [prod_add,mul_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [show (univ : Finset (Fin 4)) \ I = Iᶜ from rfl,prod_select,
    prod_mul_distrib,prod_mul_distrib]
  ring

theorem value_adapted {x : Frame K} (c d : Fin 4 → K)
    (h : ∀ i j, x i j = c i * v i j + d i * w i j) :
    value B x = ∑ I ∈ (univ : Finset (Fin 4)).powerset,
        coeff B v w I * (∏ i ∈ I, d i) * ∏ i ∈ Iᶜ, c i := by
  have he : x = _ := funext fun i => funext (h i)
  rw [he,expansion]

theorem coeff_shift (s : Fin 4 → K) (I : Finset (Fin 4)) :
    coeff B v (shift v w s) I =
      ∑ J ∈ I.powerset, coeff B v w J * ∏ i ∈ I \ J, s i := by
  simp only [coeff,value,Finset.sum_mul]
  rw [sum_comm (s := I.powerset)]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_select]
  simp only [shift]
  rw [prod_add,sum_mul,mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hj : J ⊆ I := mem_powerset.mp hJ
  have hu : Iᶜ ⊆ Jᶜ := compl_le_compl hj
  have hs : Jᶜ \ Iᶜ = I \ J := by ext; simp [and_comm]
  rw [prod_select,prod_mul_distrib,← prod_sdiff (f := fun i => v i (a i)) hu, hs]
  ring

end TwoMarked.Incidence.Geometric
