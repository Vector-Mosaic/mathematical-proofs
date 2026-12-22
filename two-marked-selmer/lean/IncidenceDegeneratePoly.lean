import IncidenceDegenerateGraph

/-! # Independent determinant relations on the two successive sets of variables -/


noncomputable section
open Cardinal Set
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace TwoMarked.Incidence.Geometric
namespace Degenerate

open MvPolynomial

variable {K : Type} [Field K] [CharZero K]

theorem graph_eval (a : Fin 6 → K) :
    aeval a (graph (X : Fin 6 → MvPolynomial (Fin 6) ℚ)).det = (graph a).det := by
  rw [AlgHom.map_det]
  change ((graph X).map (aeval (R := ℚ) a).toRingHom).det = _
  rw [graph_map]
  congr 2
  ext i
  exact aeval_X a i

theorem graph_drop (a : Fin 6 → K) (hd : (graph a).det = 0) :
    Algebra.trdeg ℚ (span ℚ a) ≤ 5 := by
  apply degree_drop ℚ (n := 5)
  intro ha
  have h : (graph (X : Fin 6 → MvPolynomial (Fin 6) ℚ)).det = 0 :=
    ha (by rw [graph_eval,hd,map_zero])
  have h' := graph_eval ![(1:K),0,0,0,0,1]
  rw [h,map_zero,graph_witness] at h'
  exact zero_ne_one h'

def rimPoly (a : Fin 6 → K) : MvPolynomial (Fin 5) (span ℚ a) :=
  (rim (fun i => C (⟨a i,gen ℚ a i⟩ : span ℚ a)) X).det

theorem rim_eval (a : Fin 6 → K) (b : Fin 5 → K) :
    aeval b (rimPoly a) = (rim a b).det := by
  rw [rimPoly,AlgHom.map_det]
  change ((rim (fun i => C (⟨a i,gen ℚ a i⟩ : span ℚ a)) X).map
    (aeval (R := span ℚ a) b).toRingHom).det = _
  rw [rim_map]
  congr 2
  · ext i
    exact aeval_C b _
  · ext i
    exact aeval_X b i

theorem rim_drop (a : Fin 6 → K) (b : Fin 5 → K)
    (hd : (rim a b).det = 0) {i : Fin 4} (htri : triangle a i ≠ 0) :
    Algebra.trdeg (span ℚ a) (span (span ℚ a) b) ≤ 4 := by
  apply degree_drop (span ℚ a) (n := 4)
  intro hb
  have h : rimPoly a = 0 := hb (by rw [rim_eval,hd,map_zero])
  have h' := rim_eval a (pick i)
  rw [h,map_zero,rim_pick] at h'
  exact mul_ne_zero (by norm_num : (-2:K) ≠ 0) htri h'.symm


end Degenerate
end TwoMarked.Incidence.Geometric
