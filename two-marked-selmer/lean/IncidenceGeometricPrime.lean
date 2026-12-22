import IncidenceGeometricMap
import IncidenceSingular

/-! Agreement with the ordinary first-order congruence lattice. -/
namespace TwoMarked.Incidence.Geometric
open Flags Finset
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {x : Flag p}

theorem eval_cast (B : Tensor) (v : Inputs) :
    value B (fun i j => (v i j : ZMod p)) = (Flags.eval B v : ZMod p) := by
  simp [value,Flags.eval]

theorem singular_iff_mem_A :
    Singular B (fun i j => (lift x i j : ZMod p)) ↔ B ∈ Flags.A x := by
  rw [Incidence.singular_iff, Grid.singular, mem_filter]
  have he (y : Flag p) :
      zeroFlag B y ↔ value B (fun i j => (lift y i j : ZMod p)) = 0 := by
    rw [zeroFlag,eval_cast,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hu (i : Fin 4) (a : Option (ZMod p)) :
      (fun k j => (lift (Function.update x i a) k j : ZMod p)) =
        Function.update (fun k j => (lift x k j : ZMod p)) i
          (fun j => (Flags.line a j : ZMod p)) := by
    rw [lift_update]
    funext k j
    by_cases h : k = i <;> simp [h]
  simp only [mem_univ,true_and,he,hu]
  constructor
  · exact fun h => ⟨h.value_eq_zero,fun i a => h.update i _⟩
  rintro ⟨-,hs⟩
  constructor
  · intro i hi
    cases hx : x i
    · simpa [lift,hx] using congrFun hi 1
    · simpa [lift,hx] using congrFun hi 0
  intro i j
  have h : ∃ a : Option (ZMod p), (fun k => (Flags.line a k : ZMod p)) = unit j := by
    fin_cases j
    · exact ⟨some 0,by funext k; fin_cases k <;> simp [Flags.line,unit]⟩
    · exact ⟨none,by funext k; fin_cases k <;> simp [Flags.line,unit]⟩
  obtain ⟨a,ha⟩ := h
  rw [← ha]
  exact hs i a

theorem singular_of_mem_A (h : B ∈ Flags.A x) :
    Singular B (fun i j => (lift x i j : ZMod p)) := singular_iff_mem_A.mpr h

end
end TwoMarked.Incidence.Geometric
