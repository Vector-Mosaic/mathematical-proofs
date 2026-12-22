import GlueGroup

/-! # Local integrality and the compact subgroups -/

open Matrix TwoMarked.Orbit
noncomputable section
namespace TwoMarked.Glue

variable {p : ℕ} [Fact p.Prime]

/-- The two rows form a basis over the p-adic integers. -/
def LocalUnit (m : Orbit.Small ℚ_[p]) : Prop := (∀ i j, ‖m i j‖ ≤ 1) ∧ ‖m.det‖ = 1

namespace LocalUnit

theorem one : LocalUnit (1 : Orbit.Small ℚ_[p]) := by
  refine ⟨fun i j => ?_, by simp⟩
  rw [Matrix.one_apply]
  split <;> simp

theorem inv {m : Orbit.Small ℚ_[p]} (hm : LocalUnit m) : LocalUnit m⁻¹ := by
  refine ⟨fun i j => ?_, by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, hm.2, inv_one]⟩
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv,
    hm.2, inv_one, one_mul, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [hm.1]

theorem mul {m n : Orbit.Small ℚ_[p]} (hm : LocalUnit m) (hn : LocalUnit n) :
    LocalUnit (m*n) := by
  refine ⟨fun i j => ?_, by rw [det_mul, norm_mul, hm.2, hn.2, mul_one]⟩
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  apply (Padic.nonarchimedean _ _).trans
  apply max_le <;> rw [norm_mul] <;>
    exact (mul_le_of_le_one_right (norm_nonneg _) (hn.1 _ _)).trans (hm.1 _ _)

theorem smul {m : Orbit.Small ℚ_[p]} (hm : LocalUnit m) {c : ℚ_[p]} (hc : ‖c‖ = 1) :
    LocalUnit (c • m) := by
  refine ⟨fun i j => ?_, by rw [det_smul, norm_mul, norm_pow, hc, hm.2, one_pow, mul_one]⟩
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
  exact hm.1 _ _

end LocalUnit

variable (p) in
/-- The subgroup of integral lifts. -/
def integral : Subgroup (G' ℚ_[p]) where
  carrier := {g | ∀ i, LocalUnit (g.val i)}
  one_mem' _ := LocalUnit.one
  mul_mem' h k i := (h i).mul (k i)
  inv_mem' h i := (h i).inv

theorem mem_integral {g : G' ℚ_[p]} : g ∈ integral p ↔ ∀ i, LocalUnit (g.val i) := Iff.rfl

variable (p) in
/-- The effective compact subgroup, i.e. transformations admitting an integral lift. -/
def K : Subgroup (G ℚ_[p]) := (integral p).map project

theorem mem_K {g : G ℚ_[p]} : g ∈ K p ↔ ∃ v ∈ integral p, project v = g :=
  Subgroup.mem_map

theorem project_mem_K {g : G' ℚ_[p]} (h : g ∈ integral p) : project g ∈ K p :=
  Subgroup.mem_map_of_mem project h

end TwoMarked.Glue
