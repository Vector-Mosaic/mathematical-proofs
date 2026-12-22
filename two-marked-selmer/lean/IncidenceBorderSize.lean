import IncidenceBorderWeights

/-! Coordinate bounds for multilinear evaluations in the normalized frame. -/

noncomputable section
namespace TwoMarked.Incidence.Border

open Flags Transference Finset

variable {r : ℝ} {B : Vec 16} {v : Inputs}

theorem cube_bound (hr : 0 ≤ r) (hB : B ∈ cube 16 ⌊r⌋₊) (i : Fin 16) :
    |(B i : ℝ)| ≤ r := by
  have hh : |B i| ≤ (⌊r⌋₊ : ℤ) := abs_le.mpr (mem_cube.mp hB i)
  exact le_trans (by exact_mod_cast hh) (Nat.floor_le hr)

def column (v : Inputs) (J : Finset (Fin 4)) (i : Fin 4) (j : Fin 2) : ℝ :=
  if i ∈ J then (v i j : ℝ) else perp v i j

theorem column_bound (hv : ∀ i, v i ≠ 0) (J : Finset (Fin 4)) (i : Fin 4) (j : Fin 2) :
    |column v J i j| * lineNorm (v i) ≤ if i ∈ J then lineNorm (v i)^2 else 1 := by
  by_cases h : i ∈ J
  · rw [column, ite_eq_left h, ite_eq_left h, sq]
    exact mul_le_mul_of_nonneg_right (Accidental.coordinate _ _) (norm_pos _ (hv i)).le
  · rw [column, ite_eq_right h, ite_eq_right h]
    exact perp_bound hv i j

theorem product_bound (hv : ∀ i, v i ≠ 0) (J : Finset (Fin 4)) (a : Fin 4 → Fin 2) :
    |∏ i, column v J i (a i)| * flagHeight v ≤ ∏ i ∈ J, lineNorm (v i)^2 := by
  rw [Finset.abs_prod, flagHeight, ← Finset.prod_mul_distrib]
  have h := Finset.prod_le_prod₀ (s := univ)
    (f := fun i => |column v J i (a i)| * lineNorm (v i))
    (g := fun i => if i ∈ J then lineNorm (v i)^2 else 1)
    (fun i _ => mul_nonneg (abs_nonneg _) (norm_pos _ (hv i)).le)
    (fun i _ => column_bound hv J i (a i))
  rw [prod_ite_mem, univ_inter] at h
  exact h

theorem sum_bound (hr : 0 ≤ r) (hB : B ∈ cube 16 ⌊r⌋₊) (hv : ∀ i, v i ≠ 0)
    (J : Finset (Fin 4)) :
    |∑ a : Fin 4 → Fin 2, (B (index a) : ℝ) * ∏ i, column v J i (a i)| * flagHeight v ≤
      16 * r * ∏ i ∈ J, lineNorm (v i)^2 := by
  apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (height_pos hv).le)
  rw [Finset.sum_mul]
  have he (a : Fin 4 → Fin 2) :
      |(B (index a) : ℝ) * ∏ i, column v J i (a i)| * flagHeight v ≤
        r * ∏ i ∈ J, lineNorm (v i)^2 := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul (cube_bound hr hB _) (product_bound hv J a)
      (mul_nonneg (abs_nonneg _) (height_pos hv).le) hr
  apply le_trans (Finset.sum_le_card_nsmul _ _ _ (fun a _ => he a))
  norm_num [Fintype.card_fun, nsmul_eq_mul, mul_assoc]

end TwoMarked.Incidence.Border

#print axioms TwoMarked.Incidence.Border.sum_bound
