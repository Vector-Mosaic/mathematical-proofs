import IncidenceDecomposableCofactor

/-!
# The cofactor quadric on three rows

A single fixed polynomial in twelve entries cuts out the necessary
condition, independently of the omitted row and the ambient field.
-/

namespace TwoMarked.Incidence.Decomposable

open Matrix Finset Bidegree MvPolynomial
open scoped NNRat

def idx : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv

def rowCode (j : Fin 4) (A : Mat) (t : Fin 12) : ℤ :=
  A (j.succAbove (idx.symm t).1) (idx.symm t).2

lemma code_eq_rows {j : Fin 4} {A B : Mat} (h : rowCode j A = rowCode j B)
    {i : Fin 4} (hi : i ≠ j) : A i = B i := by
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hi
  funext k
  simpa [rowCode] using congrFun h (idx (u,k))

lemma code_eq_adj {j : Fin 4} {A B : Mat} (h : rowCode j A = rowCode j B) (i : Fin 4) :
    A.adjugate i j = B.adjugate i j := by
  rw [adjugate_apply,adjugate_apply]
  refine congrArg Matrix.det ?_
  ext k l
  by_cases hk : k = j
  · subst k; simp
  · rw [updateRow_ne hk,updateRow_ne hk,code_eq_rows h hk]

noncomputable def variableRows : Matrix (Fin 3) (Fin 4) (MvPolynomial (Fin 12) ℤ) :=
  Matrix.of fun i j => X (idx (i,j))

noncomputable def cofactor (i : Fin 4) : MvPolynomial (Fin 12) ℤ :=
  (-1)^i.val * (variableRows.submatrix id i.succAbove).det

noncomputable def testPoly : MvPolynomial (Fin 12) ℤ := cofactor 0*cofactor 3 - cofactor 1*cofactor 2

lemma eval_cofactor (A : Mat) (j i : Fin 4) :
    (-1:ℤ)^j.val * eval (rowCode j A) (cofactor i) = A.adjugate i j := by
  rw [cofactor,adjugate_fin_succ_eq_det_submatrix,map_mul,map_pow,map_neg,map_one,
    RingHom.map_det_submatrix,pow_add,mul_assoc]
  have h : (variableRows.map ⇑(eval (rowCode j A))).submatrix id i.succAbove =
      A.submatrix j.succAbove i.succAbove := by
    ext u v
    simp [variableRows,rowCode]
  rw [h]

lemma eval_test (A : Mat) (j : Fin 4) : eval (rowCode j A) testPoly =
    A.adjugate 0 j * A.adjugate 3 j - A.adjugate 1 j * A.adjugate 2 j := by
  simp only [testPoly,map_sub,map_mul,←eval_cofactor A j]
  have h : ((-1:ℤ)^j.val)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
  linear_combination -(eval (rowCode j A) (cofactor 0)*eval (rowCode j A) (cofactor 3) -
    eval (rowCode j A) (cofactor 1)*eval (rowCode j A) (cofactor 2))*h

lemma test_ne : testPoly ≠ 0 := by
  let A : Mat := !![1,0,0,1;0,1,0,0;0,0,1,0;0,0,0,0]
  have h : eval (rowCode 3 A) testPoly = -1 := by
    rw [eval_test]
    norm_num [adjugate_fin_succ_eq_det_submatrix,Matrix.det_fin_three,A,Fin.succAbove]
  intro h₀
  simp [h₀] at h

def axis (r : ℕ) : Finset ℤ := Icc (-(r:ℤ)) r

lemma axis_card (r : ℕ) : (axis r).card = 2*r+1 := by
  rw [axis, Int.card_Icc]
  omega

def rowHeight (A : Mat) (r : ℕ) := ∀ i j, |A i j| ≤ (r:ℤ)

theorem test_count {K : Type} [Field K] [CharZero K] {r : ℕ} (j : Fin 4) (S : Finset Mat)
    (hS : ∀ A ∈ S, rowHeight A r ∧ Decomposable K A) :
    (S.image (rowCode j)).card ≤ testPoly.totalDegree*(2*r+1)^11 := by
  let F := Fintype.piFinset fun _ : Fin 12 => axis r
  let H := F.filter fun f => eval f testPoly = 0
  have hh : H.card ≤ testPoly.totalDegree*(axis r).card^11 := by
    have h := schwartz_zippel_totalDegree test_ne (axis r)
    have hp : (0:ℚ≥0) < (axis r).card := by rw [axis_card]; positivity
    have h₁ : (H.card:ℚ≥0) * (axis r).card ≤ (testPoly.totalDegree:ℚ≥0)*(axis r).card^12 :=
      (div_le_div_iff₀ (pow_pos hp 12) hp).mp h
    have h₂ : H.card * (axis r).card ≤ testPoly.totalDegree*(axis r).card^12 := by
      exact_mod_cast h₁
    rw [pow_succ,←mul_assoc] at h₂
    exact Nat.le_of_mul_le_mul_right h₂ (by rw [axis_card];omega)
  rw [axis_card] at hh
  refine (card_le_card ?_).trans hh
  intro f hf
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hf
  obtain ⟨hs,hd⟩ := hS A hA
  apply mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun t => mem_Icc.mpr (abs_le.mp (hs _ _))),?_⟩
  rw [eval_test,quad_eq hd,sub_self]

end TwoMarked.Incidence.Decomposable

#print axioms TwoMarked.Incidence.Decomposable.test_count
