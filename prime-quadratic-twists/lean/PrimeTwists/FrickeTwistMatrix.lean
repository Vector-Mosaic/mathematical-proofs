module

public import Mathlib
public import TauCeti.NumberTheory.ModularForms.Fricke.Normalized
public import TauCeti.NumberTheory.ModularForms.Twist.Basic
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic

@[expose] public section

/-!
# Moving a rational translation past the Fricke matrix

For N a b congruent to −1 modulo m, the matrix with rows (e, a)
and (N b, m), where m e = 1 + N a b, belongs to Γ₀(N). This gives the
identity between the translates at levels N and N m². The scalar matrix
m I acts trivially in weight two.
-/

namespace PrimeTwists

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped MatrixGroups ModularForm

variable {N m : ℕ} [NeZero N] [NeZero m]

/-- The exact identity in GL₂(ℝ), including the scalar needed for equal
determinants. The translated arguments use the least nonnegative lifts. -/
theorem fricke_translate_matrix {a b : ZMod m} (hab : (N : ZMod m) * a * b = -1) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧
      upperRightHom ((a.val : ℝ) / m) * frickeGL ℝ (N * m ^ 2) =
        Matrix.GeneralLinearGroup.scalar (Fin 2)
          (Units.mk0 (m : ℝ) (Nat.cast_ne_zero.mpr (NeZero.ne m))) *
          ((mapGL ℝ γ * frickeGL ℝ N) * upperRightHom ((b.val : ℝ) / m)) := by
  obtain ⟨e, he⟩ : (m : ℤ) ∣ 1 + (N : ℤ) * a.val * b.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hab]
  let γ : SL(2, ℤ) := ⟨!![e, (a.val : ℤ); (N : ℤ) * b.val, m], by
    rw [Matrix.det_fin_two_of]
    linear_combination -he⟩
  have hγ : (γ : Matrix (Fin 2) (Fin 2) ℤ) =
      !![e, (a.val : ℤ); (N : ℤ) * b.val, m] := rfl
  refine ⟨γ, ?_, ?_⟩
  · rw [Gamma0_mem]
    simp [hγ]
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have heR : 1 + (N : ℝ) * a.val * b.val = (m : ℝ) * e := by exact_mod_cast he
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar,
      mapGL_coe_matrix, Matrix.natCast_apply, hγ] <;> field_simp
  · rw [ZMod.cast_eq_val, ZMod.cast_eq_val]
    linear_combination -heR
  · right
    ring

/-- Normalization contributes the zeroth power of the square root of the
level in weight two. -/
theorem coe_fricke_weight_two (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) :
    ⇑(normalizedFrickeOperatorCusp 2 f) = ⇑f ∣[(2 : ℤ)] frickeGL ℝ N := by
  rw [coe_normalizedFrickeOperatorCusp, atkinLehnerNormalizer_def, sub_self, zpow_zero,
    one_smul]

/-- A translate of a Fricke eigenform with trivial nebentypus is carried to
the paired translate multiplied by the original eigenvalue. -/
theorem fricke_translate_slash (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2)
    (hne : f ∈ cuspFormCharSpace 2 1) {c : ℂ}
    (hw : normalizedFrickeOperatorCusp 2 f = c • f)
    {a b : ZMod m} (hab : (N : ZMod m) * a * b = -1) :
    (⇑f ∣[(2 : ℤ)] upperRightHom ((a.val : ℝ) / m)) ∣[(2 : ℤ)] frickeGL ℝ (N * m ^ 2) =
      c • (⇑f ∣[(2 : ℤ)] upperRightHom ((b.val : ℝ) / m)) := by
  obtain ⟨γ, hγ, he⟩ := fricke_translate_matrix hab
  have hΓ : ⇑f ∣[(2 : ℤ)] mapGL ℝ γ = ⇑f := by
    simpa using (mem_cuspFormCharSpace_iff_nebentypus 2 1 f).mp hne ⟨γ, hγ⟩
  rw [← SlashAction.slash_mul, he, SlashAction.slash_mul, ModularForm.slash_scalar,
    sub_self, zpow_zero, one_smul, SlashAction.slash_mul, SlashAction.slash_mul, hΓ,
    ← coe_fricke_weight_two, hw, FunLike.coe_smul]
  ext z
  simp only [ModularForm.slash_upperRightHom_apply, Pi.smul_apply]

#print axioms fricke_translate_matrix
#print axioms fricke_translate_slash

end PrimeTwists
