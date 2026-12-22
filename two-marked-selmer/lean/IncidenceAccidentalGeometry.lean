import IncidenceAccidentalSystem
import IncidenceGeometric

/-! The polynomial test detects a second flag, component by component. -/
noncomputable section
open Finset
open scoped Classical
namespace TwoMarked.Incidence.Accidental
open Flags Geometric

variable {K : Type} [Field K] (B : Tensor) (v : Inputs)

lemma contraction_eq (y : Frame K) (i : Fin 4) (j : Fin 2) :
    value B (Function.update y i (unit j)) =
      ∑ a : Fin 4 → Fin 2, (B (index a) : K) *
        ∏ k, if k = i then (if a k = j then 1 else 0) else y k (a k) := by
  unfold value
  apply sum_congr rfl
  intro a _
  rw [algebraMap_int_eq]
  congr 1
  apply prod_congr rfl
  intro k _
  by_cases h : k = i <;> simp [h,unit]

theorem exists_solution_iff :
    (∃ x : Unknown → K, solution B v x) ↔
      ¬ Geometric.Unique B (fun i j => (v i j : K)) := by
  constructor
  · rintro ⟨x,hx⟩ hu
    obtain ⟨hc,hl,hd⟩ := (solution_iff B v x).mp hx
    have hs : Singular B (lines x) := by
      refine ⟨fun i h => ?_,fun i j => by rw [contraction_eq]; exact hc i j⟩
      exact (certificate (lines x i)).mp ⟨_,hl i⟩ (fun j => congrFun h j)
    apply (certificate (fun i => Geometric.wedge (fun j => (v i j : K)) (lines x i))).mp
      _ (hu _ hs)
    exact ⟨_,hd⟩
  · intro h
    unfold Geometric.Unique at h
    obtain ⟨y,hy⟩ := not_forall.mp h
    have hs : Singular B y := Classical.byContradiction fun hn => hy (fun h => (hn h).elim)
    have hn : ¬ Same (fun i j => (v i j : K)) y := fun hc => hy (fun _ => hc)
    obtain ⟨t,ht⟩ := (certificate (fun i => Geometric.wedge (fun j => (v i j : K)) (y i))).mpr hn
    have hl (i : Fin 4) : ∃ g : Fin 2 → K, (∑ j, y i j * g j) = 1 :=
      (certificate (y i)).mpr (fun h => hs.1 i (funext h))
    choose z hz using hl
    let x : Unknown → K :=
      Sum.elim (fun s => y s.1 s.2) (Sum.elim (fun s => z s.1 s.2) t)
    refine ⟨x,(solution_iff B v x).mpr ⟨fun i j => ?_,hz,ht⟩⟩
    rw [←contraction_eq]
    exact hs.2 i j

theorem different_of_small {p : ℕ} {x : Flag p} (hb : Balanced x)
    (hv : ∀ i, v i ≠ 0) (hh : flagHeight v < (p : ℝ)^((196:ℝ)/100)) :
    ¬Same (fun i j => (v i j : ZMod p)) (fun i j => (lift x i j : ZMod p)) := by
  intro he
  apply hh.not_ge
  apply flagHeight_ge x hb v hv
  intro i
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e := he i
  simp only [Geometric.wedge,sub_eq_zero] at e
  rw [Flags.wedge,Int.cast_sub,Int.cast_mul,Int.cast_mul,sub_eq_zero,mul_comm,mul_comm (lift x i 1 : ZMod p)]
  exact e.symm

end TwoMarked.Incidence.Accidental
