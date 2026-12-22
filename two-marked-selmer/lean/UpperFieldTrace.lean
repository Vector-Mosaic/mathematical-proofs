import UpperFieldBasis

/-! # Traces of a monic cubic generator

The multiplication matrix is computed on 1,u,u². Trace and discriminant
calculations therefore work for any cubic number field. -/

noncomputable section
open scoped Classical NumberField Matrix
open NumberField Module Algebra IntermediateField Polynomial
namespace TwoMarked.UpperBound

variable (K : Type) [Field K] [NumberField K]

lemma three_basis (hK : finrank ℚ K = 3) (u : K) (hgen : ℚ⟮u⟯ = ⊤) :
    ∃ b : Basis (Fin 3) ℚ K, b 0 = 1 ∧ b 1 = u ∧ b 2 = u^2 := by
  let hi := Algebra.IsIntegral.isIntegral (R := ℚ) u
  have hg : Algebra.adjoin ℚ ({u} : Set K) = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,hgen]
    rfl
  let p := PowerBasis.ofAdjoinEqTop hi hg
  let e := finCongr (p.finrank.symm.trans hK)
  refine ⟨p.basis.reindex e, ?_⟩
  have hb (i : Fin 3) : (p.basis.reindex e) i = u^(i.val) := by
    rw [Basis.coe_reindex,Function.comp_apply,p.basis_eq_pow]
    rfl
  simp only [hb]
  norm_num

omit [NumberField K] in
lemma eval_relation (P : Cubic ℤ) (hm : P.a = 1) (u : K)
    (hroot : aeval u P.toPoly = 0) :
    u^3 + P.b*u^2 + P.c*u + P.d = 0 := by
  simp only [Cubic.toPoly, map_add, map_mul, map_pow, aeval_X, aeval_C, hm, map_one,
    one_mul] at hroot
  exact hroot

def companion (P : Cubic ℤ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0,0,-(P.d:ℚ); 1,0,-(P.c:ℚ); 0,1,-(P.b:ℚ)]

lemma mul_companion (hK : finrank ℚ K = 3) (P : Cubic ℤ) (hm : P.a = 1)
    (u : K) (hroot : aeval u P.toPoly = 0) (hgen : ℚ⟮u⟯ = ⊤) :
    ∃ b : Basis (Fin 3) ℚ K, leftMulMatrix b u = companion P := by
  obtain ⟨b,h₀,h₁,h₂⟩ := three_basis K hK u hgen
  refine ⟨b,?_⟩
  have he₀ : u * b 0 = b 1 := by rw [h₀,h₁,mul_one]
  have he₁ : u * b 1 = b 2 := by rw [h₁,h₂,pow_two]
  have he₂ : u * b 2 = -(P.d : ℚ) • b 0 + -(P.c : ℚ) • b 1 + -(P.b : ℚ) • b 2 := by
    rw [h₀,h₁,h₂]
    simp only [Algebra.smul_def, map_neg, map_intCast]
    linear_combination eval_relation K P hm u hroot
  ext i j
  rw [leftMulMatrix_eq_repr_mul]
  fin_cases j <;> fin_cases i <;>
    simp [he₀,he₁,he₂,companion,Basis.repr_self]

theorem power_traces (hK : finrank ℚ K = 3) (P : Cubic ℤ) (hm : P.a = 1)
    (u : K) (hroot : aeval u P.toPoly = 0) (hgen : ℚ⟮u⟯ = ⊤) :
    Algebra.trace ℚ K u = -(P.b : ℚ) ∧
    Algebra.trace ℚ K (u^2) = (P.b : ℚ)^2 - 2*P.c := by
  obtain ⟨b,hb⟩ := mul_companion K hK P hm u hroot hgen
  rw [trace_eq_matrix_trace b,trace_eq_matrix_trace b,map_pow,hb]
  simp [companion,pow_two,Matrix.trace,Fin.sum_univ_succ]
  ring

theorem short_trace (hK : finrank ℚ K = 3) (P : Cubic ℤ) (hm : P.a = 1)
    (hb : P.b = 0) (u : K) (hroot : aeval u P.toPoly = 0) (hgen : ℚ⟮u⟯ = ⊤) :
    Algebra.trace ℚ K u = 0 := by
  rw [(power_traces K hK P hm u hroot hgen).1,hb,Int.cast_zero,neg_zero]

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.power_traces
