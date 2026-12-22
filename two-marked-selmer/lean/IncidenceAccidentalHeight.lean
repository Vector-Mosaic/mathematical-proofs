import IncidenceHeight
import Incidence

/-! The height obstruction and the size of the integral parameters. -/
noncomputable section
open Finset Filter
namespace TwoMarked.Incidence.Accidental
open Flags Transference

lemma coordinate (v : Row) (j : Fin 2) : |(v j : ℝ)| ≤ lineNorm v := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  fin_cases j
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

lemma line_ge_one {v : Row} (h : v ≠ 0) : 1 ≤ lineNorm v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact le_trans (by exact_mod_cast Int.one_le_abs (show v j ≠ 0 from hj)) (coordinate v j)

lemma parameter_bound {v : Inputs} (hv : ∀ i, v i ≠ 0) (i : Fin 4) (j : Fin 2) :
    |(v i j : ℝ)| ≤ flagHeight v := by
  have he : 1 ≤ ∏ k ∈ univ.erase i, lineNorm (v k) :=
    one_le_prod₀ (fun k _ => line_ge_one (hv k))
  rw [flagHeight,←mul_prod_erase _ _ (mem_univ i)]
  exact (coordinate _ j).trans (le_mul_of_one_le_right (zero_le_one.trans (line_ge_one (hv i))) he)

/-- There is a positive gap between the exponent in the height lower
bound at a balanced prime and the exponent in the bordered upper bound. -/
lemma eventually_small : ∀ᶠ T : ℝ in atTop,
    120 * (32 * T^((1:ℝ)/3+1/35976))^5 < T^((196:ℝ)/100) := by
  let e := (1:ℝ)/3 + 1/35976
  have he : 0 < (196:ℝ)/100 - e * ↑(5:ℕ) := by norm_num [e]
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_gt_atTop (120*32^5))] with T hT hs
  change 120 * (32 * T^e)^5 < _
  rw [mul_pow,←mul_assoc,←Real.rpow_mul_natCast hT.le]
  have hm := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hT (e * ↑(5:ℕ)))
  rwa [←Real.rpow_add hT,sub_add_cancel] at hm

lemma cube_bound {T : ℝ} (ht : 2 ≤ T) {B : Tensor}
    (hb : B ∈ cube 16 ⌊T^((1:ℝ)/3+1/35976)⌋₊) (i : Fin 16) : |(B i : ℝ)| ≤ T^2 := by
  have hr : 0 < T := by linarith
  have h := abs_le.mpr (mem_cube.mp hb i)
  apply le_trans (show |(B i : ℝ)| ≤ (⌊T^((1:ℝ)/3+1/35976)⌋₊ : ℝ) by exact_mod_cast h)
  apply (Nat.floor_le (by positivity)).trans
  rw [←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

end TwoMarked.Incidence.Accidental
