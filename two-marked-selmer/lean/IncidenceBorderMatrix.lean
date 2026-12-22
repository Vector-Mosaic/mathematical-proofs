import IncidenceBorderSize
import IncidenceGeometric

/-! The complementary pairs, triples and the final entry all obey the
same weighted bound once the rows and columns are indexed together. -/

noncomputable section
namespace TwoMarked.Incidence.Border
open Geometric Flags Transference Finset

def real (v : Inputs) : Geometric.Frame ℝ := fun i j => v i j

variable {r : ℝ} {B : Vec 16} {v : Inputs}

theorem coeff_bound (hr : 0 ≤ r) (hB : B ∈ cube 16 ⌊r⌋₊) (hv : ∀ i, v i ≠ 0)
    (J : Finset (Fin 4)) :
    |Geometric.coeff B (real v) (perp v) Jᶜ| * flagHeight v ≤
      16 * r * ∏ i ∈ J, lineNorm (v i)^2 := by
  have he : Geometric.select (real v) (perp v) Jᶜ = column v J := by
    funext i j
    by_cases h : i ∈ J <;> simp [Geometric.select, column, h, real]
  rw [Geometric.coeff,he]
  exact sum_bound hr hB hv J

theorem single_bound (hr : 0 ≤ r) (hB : B ∈ cube 16 ⌊r⌋₊) (hv : ∀ i, v i ≠ 0)
    (i : Fin 4) :
    |n B (real v) (perp v) i| * flagHeight v ≤ 32 * r * lineNorm (v i)^2 := by
  have h := coeff_bound hr hB hv {i}
  rw [Finset.prod_singleton] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem pair_bound (hr : 0 ≤ r) (hB : B ∈ cube 16 ⌊r⌋₊) (hv : ∀ i, v i ≠ 0)
    (i j : Fin 4) :
    |M B (real v) (perp v) i j| * flagHeight v ≤ 32 * r * (lineNorm (v i)^2 * lineNorm (v j)^2) := by
  by_cases hij : i = j
  · rw [hij, M_diag, abs_zero, zero_mul]
    positivity
  have h := coeff_bound hr hB hv {i,j}
  rw [Finset.prod_insert (by simpa using hij),Finset.prod_singleton] at h
  rw [M, Matrix.of_apply, ite_eq_right hij]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem tensor_bound (hr : 0 ≤ r) (hB : B ∈ cube 16 ⌊r⌋₊) (hv : ∀ i, v i ≠ 0)
    (i j : Fin 5) :
    |border B (real v) (perp v) i j| * flagHeight v ≤ 32 * r * (weight v i * weight v j) := by
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · have h := coeff_bound hr hB hv ∅
    rw [compl_empty, coeff_univ, Finset.prod_empty, mul_one] at h
    rw [border_last_last, abs_mul, mul_assoc, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    simp only [weight, Fin.lastCases_last, mul_one, t]
    linarith
  · rw [border_last_cast]
    simp only [weight, Fin.lastCases_castSucc, Fin.lastCases_last, one_mul]
    exact single_bound hr hB hv _
  · rw [border_cast_last]
    simp only [weight, Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]
    exact single_bound hr hB hv _
  · rw [border_cast_cast]
    simp only [weight, Fin.lastCases_castSucc]
    exact pair_bound hr hB hv _ _

end TwoMarked.Incidence.Border

#print axioms TwoMarked.Incidence.Border.tensor_bound
