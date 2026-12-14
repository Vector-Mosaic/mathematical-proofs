import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Regularized Dirichlet functions and primitive reflection

For a principal character use the continuation with its residue filled
in at one. The real gamma quotient depends only on parity. Its denominator
may be at a pole, so the reflection formula never cancels that factor.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter DirichletCharacter
open scoped Classical Topology Real

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}

/-- Multiplication by s−1 with the removable singularity filled in. -/
def regL (s : ℂ) : ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q s else (s - 1) * χ.LFunction s

theorem regL_of_ne_one (hs : s ≠ 1) : regL χ s = (s - 1) * χ.LFunction s := by
  by_cases h : χ = 1
  · subst χ
    rw [regL, ite_eq_left rfl, LFunctionTrivChar₁, Function.update_of_ne hs]
  · exact ite_eq_right h

theorem regL_one : regL χ 1 =
    if χ = 1 then ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℂ)) else 0 := by
  simp [regL, LFunctionTrivChar₁]

theorem regL_of_ne_principal (h : χ ≠ 1) (s : ℂ) :
    regL χ s = (s - 1) * χ.LFunction s := ite_eq_right h

@[fun_prop]
theorem differentiable_regL : Differentiable ℂ (regL χ) := by
  unfold regL
  by_cases h : χ = 1
  · simpa only [ite_eq_left h] using differentiable_LFunctionTrivChar₁ q
  · simp only [ite_eq_right h]
    exact (differentiable_id.sub_const _).mul (differentiable_LFunction h)

theorem analyticAt_regL (s : ℂ) : AnalyticAt ℂ (regL χ) s :=
  (differentiable_regL χ).analyticAt s

/-- The two archimedean factors with the regularizing multiplier. -/
def K (even : Prop) (s : ℂ) : ℂ :=
  (s - 1) * (if even then Gammaℝ (1 - s) / Gammaℝ s
    else Gammaℝ (1 - s + 1) / Gammaℝ (s + 1))

omit [NeZero q] in
private theorem gamma_pos_half {s : ℂ} (hs : 0 < s.re) :
    χ.gammaFactor s ≠ 0 := by
  rw [gammaFactor]
  split
  · exact Gammaℝ_ne_zero_of_re_pos hs
  · exact Gammaℝ_ne_zero_of_re_pos (by simpa using add_pos hs zero_lt_one)

omit [NeZero q] in
private theorem inv_even_iff : χ⁻¹.Even ↔ χ.Even := by
  rw [DirichletCharacter.Even, DirichletCharacter.Even, ← MulChar.star_apply']
  change star (χ (-1)) = 1 ↔ χ (-1) = 1
  exact star_injective.eq_iff' (star_one ℂ)

/-- The primitive functional equation on the left of the critical line.
Only the modulus-one case at zero requires a separate treatment. -/
theorem regL_reflect_LFunction (hχ : χ.IsPrimitive) (hs : s.re ≤ 1/2)
    (h₀ : s ≠ 0 ∨ q ≠ 1) :
    regL χ s = K χ.Even s * (q : ℂ) ^ ((1 : ℂ) / 2 - s) * χ.rootNumber *
      χ⁻¹.LFunction (1 - s) := by
  have h₁ : s ≠ 1 := by rintro rfl; norm_num at hs
  have ht : 0 < (1 - s).re := by rw [sub_re, one_re]; linarith
  have he := hχ.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel, show 1 - s - 1 / 2 = 1 / 2 - s by ring] at he
  have hL : χ⁻¹.completedLFunction (1 - s) =
      χ⁻¹.gammaFactor (1 - s) * χ⁻¹.LFunction (1 - s) := by
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl (sub_ne_zero.mpr h₁.symm))]
    exact (mul_div_cancel₀ _ (gamma_pos_half _ ht)).symm
  rw [regL_of_ne_one _ h₁, LFunction_eq_completed_div_gammaFactor _ _ h₀, he, hL,
    K, gammaFactor, gammaFactor, inv_even_iff]
  split <;> ring

theorem regL_reflect_of_neg (hχ : χ.IsPrimitive) (hs : s.re < 0) :
    regL χ s = K χ.Even s * (q : ℂ) ^ ((1 : ℂ) / 2 - s) * χ.rootNumber *
      LSeries (fun n : ℕ => χ⁻¹ n) (1 - s) := by
  have ht : 1 < (1 - s).re := by rw [sub_re, one_re]; linarith
  rw [regL_reflect_LFunction χ hχ (by linarith) (.inl (by rintro rfl; norm_num at hs)),
    LFunction_eq_LSeries _ ht]

theorem regL_reflect (hχ : χ.IsPrimitive) (hs : s.re < -3/2) :
    regL χ s = K χ.Even s * (q : ℂ) ^ ((1 : ℂ) / 2 - s) * χ.rootNumber *
      LSeries (fun n : ℕ => χ⁻¹ n) (1 - s) :=
  regL_reflect_of_neg χ hχ (by linarith)

#print axioms regL_of_ne_one
#print axioms regL_one
#print axioms differentiable_regL
#print axioms regL_reflect_LFunction
#print axioms regL_reflect

end PrimeTwists.Moment
