import IncidenceDegenerateField

/-! # Pair and border variables

Write the six entries of a symmetric hollow matrix in lexicographic
order. The seventh through eleventh entries are the final column of its
symmetric border. The last of those equals twice the degree-four term.
-/

noncomputable section
open Cardinal Set
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace TwoMarked.Incidence.Geometric
namespace Degenerate

open Matrix

section Ring
variable {R : Type} [CommRing R]
def graph (a : Fin 6 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, a 0, a 1, a 2;
    a 0, 0, a 3, a 4;
    a 1, a 3, 0, a 5;
    a 2, a 4, a 5, 0]

def rim (a : Fin 6 → R) (b : Fin 5 → R) : Matrix (Fin 5) (Fin 5) R :=
  !![0, a 0, a 1, a 2, b 0;
    a 0, 0, a 3, a 4, b 1;
    a 1, a 3, 0, a 5, b 2;
    a 2, a 4, a 5, 0, b 3;
    b 0, b 1, b 2, b 3, b 4]

variable {S : Type} [CommRing S]

theorem graph_map (f : R →+* S) (a : Fin 6 → R) :
    (graph a).map f = graph (f ∘ a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [graph]

theorem rim_map (f : R →+* S) (a : Fin 6 → R) (b : Fin 5 → R) :
    (rim a b).map f = rim (f ∘ a) (f ∘ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rim]

theorem graph_witness :
    (graph ![(1:R),0,0,0,0,1]).det = 1 := by
  rw [det_succ_row_zero]
  simp [graph,Fin.sum_univ_four,det_fin_three,Fin.succAbove,Fin.ext_iff]

def triangle (a : Fin 6 → R) : Fin 4 → R :=
  ![a 3 * a 4 * a 5,a 1 * a 2 * a 5,a 0 * a 2 * a 4,a 0 * a 1 * a 3]

def pick (i : Fin 4) : Fin 5 → R :=
  fun j => if j = i.castSucc then 1 else 0

set_option maxHeartbeats 2000000 in
theorem rim_pick (a : Fin 6 → R) (i : Fin 4) :
    (rim a (pick i)).det = -2 * triangle a i := by
  rw [det_succ_row _ 4]
  fin_cases i <;>
    simp [Fin.sum_univ_succ,rim,pick,triangle,Fin.ext_iff] <;>
    rw [det_succ_column _ 3] <;>
    simp [Fin.sum_univ_four,det_fin_three,Fin.succAbove,Fin.ext_iff] <;> ring

end Ring

end Degenerate
end TwoMarked.Incidence.Geometric
