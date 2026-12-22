import IncidenceDegenerateTower
import IncidenceDegeneratePoly

/-! # Nine parameters before moving the flag

If a triangle of the hollow matrix has nonzero edge product, the two
successive determinants each give a genuine equation. If every triangle
has zero edge product then at least two variables vanish outright. This
avoids any rank stratification or choice of kernel vectors. -/


noncomputable section
open Cardinal Set
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace TwoMarked.Incidence.Geometric
namespace Degenerate

variable {K : Type} [Field K] [CharZero K]

theorem sparse (a : Fin 6 → K) (h : ∀ i, triangle a i = 0) :
    Algebra.trdeg ℚ (span ℚ a) ≤ 4 := by
  by_cases h0 : a 0 = 0
  · have h' : a 3 * a 4 * a 5 = 0 := h 0
    rcases mul_eq_zero.mp h' with h34 | h5
    · rcases mul_eq_zero.mp h34 with h3 | h4
      · exact two_zeros a (by decide) h0 h3
      · exact two_zeros a (by decide) h0 h4
    · exact two_zeros a (by decide) h0 h5
  have h24 : a 0 * a 2 * a 4 = 0 := h 2
  have h13 : a 0 * a 1 * a 3 = 0 := h 3
  simp only [mul_eq_zero,h0,false_or] at h24 h13
  rcases h24 with h2 | h4 <;> rcases h13 with h1 | h3
  · exact two_zeros a (by decide) h2 h1
  · exact two_zeros a (by decide) h2 h3
  · exact two_zeros a (by decide) h4 h1
  · exact two_zeros a (by decide) h4 h3

theorem nine (a : Fin 6 → K) (b : Fin 5 → K)
    (hd : (graph a).det = 0) (hL : (rim a b).det = 0) :
    Algebra.trdeg ℚ (extend (span ℚ a) b) ≤ 9 := by
  rw [extend_degree]
  by_cases h : ∀ i, triangle a i = 0
  · refine (add_le_add (sparse a h) (degree_le (span ℚ a) b)).trans ?_
    rw [Cardinal.mk_fin]
    norm_num
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (add_le_add (graph_drop a hd) (rim_drop a b hL hi)).trans (by norm_num)

theorem thirteen (a : Fin 6 → K) (b : Fin 5 → K) (z : Fin 4 → K)
    (hd : (graph a).det = 0) (hL : (rim a b).det = 0) :
    Algebra.trdeg ℚ (extend (extend (span ℚ a) b) z) ≤ 13 := by
  rw [extend_degree]
  refine (add_le_add (nine a b hd hL) (degree_le _ z)).trans ?_
  rw [Cardinal.mk_fin]
  norm_num


end Degenerate
end TwoMarked.Incidence.Geometric
