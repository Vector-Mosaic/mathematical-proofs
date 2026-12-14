import ECBase

/-!
# Generating the full algebra of two-by-two matrices

Write a relation among the four matrices as `A + B y = 0`, where both
`A` and `B` are linear polynomials in `x`. Commuting with `x` gives
`B (x y - y x) = 0`. Invertibility forces both polynomials to vanish.
Commuting each with `y` then recovers its coefficients.
-/

namespace PrimeTwists.Elliptic

/-- Two matrices with invertible commutator generate the full matrix algebra. -/
theorem matrix_basis {K : Type} [Field K] (x y : Matrix (Fin 2) (Fin 2) K)
    (h : (x * y - y * x).det ≠ 0) :
    ∃ b : Module.Basis (Fin 4) K (Matrix (Fin 2) (Fin 2) K), ⇑b = ![1, x, y, x * y] := by
  have hu : IsUnit (x * y - y * x) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  let p (a b : K) := a • (1 : Matrix (Fin 2) (Fin 2) K) + b • x
  have comm (a b : K) : x * p a b = p a b * x := by
    simp [p, mul_add, add_mul]
  have coeff (a b : K) (hp : p a b = 0) : a = 0 ∧ b = 0 := by
    have hb : b • (x * y - y * x) = 0 := calc
      _ = p a b * y - y * p a b := by
        simp [p, add_mul, mul_add, smul_sub]
      _ = 0 := by rw [hp, zero_mul, mul_zero, sub_zero]
    have hz := (smul_eq_zero.mp hb).resolve_right hu.ne_zero
    refine ⟨?_, hz⟩
    simp only [p, hz, zero_smul, add_zero] at hp
    exact (smul_eq_zero.mp hp).resolve_right one_ne_zero
  have li : LinearIndependent K ![1, x, y, x * y] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hr : p (c 0) (c 1) + p (c 2) (c 3) * y = 0 := by
      simpa [Fin.sum_univ_succ, p, add_mul, add_assoc] using hc
    have hB : p (c 2) (c 3) = 0 := by
      apply hu.mul_right_cancel
      rw [zero_mul, mul_sub, ← mul_assoc, ← comm, mul_assoc, ← mul_assoc _ y x,
        eq_neg_of_add_eq_zero_right hr, mul_neg, neg_mul, comm, sub_self]
    have hA : p (c 0) (c 1) = 0 := by simpa [hB] using hr
    obtain ⟨ha, hb⟩ := coeff _ _ hA
    obtain ⟨hc, hd⟩ := coeff _ _ hB
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have dim : Fintype.card (Fin 4) = Module.finrank K (Matrix (Fin 2) (Fin 2) K) := by
    norm_num [Module.finrank_matrix]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank li dim,
    coe_basisOfLinearIndependentOfCardEqFinrank li dim⟩

end PrimeTwists.Elliptic
