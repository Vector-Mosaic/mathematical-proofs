import QuarticTensorSection
import LocalLiftSoluble
import LocalLiftClass

/-! The finite sieve sees the tensor with entries doubled. Its soluble
quartic comes from a point in the first direction of the C_Q section. -/

noncomputable section
open scoped Classical
namespace TwoMarked
namespace LocalLift
open Orbit QuarticGap

variable {K : Type} [Field K] {a b r s : K}

theorem Soluble.transform {B : Mat K} (h : Soluble B) {g : Fin 4 → Orbit.Small K}
    (hg : factor g ≠ 0) : Soluble (Orbit.transform g B) := by
  obtain ⟨u,v,hv,hq⟩ := h
  let A := g 0
  have hd : A.det ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hg)
  let x := A 1 1 * u - A 1 0 * v
  let y := A 0 0 * v - A 0 1 * u
  have hx : sub₀ (g 0) x y = A.det * u := by
    change sub₀ A x y = _
    rw [sub₀,Matrix.det_fin_two]
    unfold x y
    ring
  have hy : sub₁ (g 0) x y = A.det * v := by
    change sub₁ A x y = _
    rw [sub₁,Matrix.det_fin_two]
    unfold x y
    ring
  refine ⟨x,y,?_,?_⟩
  · by_contra! hxy
    rw [hxy.1,hxy.2,sub₀,mul_zero,mul_zero,zero_add] at hx
    rw [hxy.1,hxy.2,sub₁,mul_zero,mul_zero,zero_add] at hy
    exact hv.elim (fun hu => mul_ne_zero hd hu hx.symm) (fun h => mul_ne_zero hd h hy.symm)
  rw [firstQuartic_covariant,hx,hy,eval_scale]
  exact IsSquare.mul ⟨_,pow_two _⟩ (IsSquare.mul ⟨A.det^2,by ring⟩ hq)

theorem Represents.soluble {P : (E a b r s).toAffine.Point} {B : Mat K}
    (h : Represents P B) : Soluble B := by
  rcases h with ⟨_,rfl⟩ | ⟨_,x,y,_,_,_,_,_,g,hg,rfl⟩
  · refine ⟨0,1,Or.inr one_ne_zero,0,?_⟩
    change eval (quarticOf (B0 a b r s) 0) 0 1 = _
    rw [quarticOf_B0]
    simp [eval,cubicForm]
  · apply Soluble.transform _ (left_ne_zero_of_mul (hg.trans_ne one_ne_zero))
    refine ⟨1,0,Or.inl one_ne_zero,y,?_⟩
    rw [firstQuartic_eval]
    simp [qdisc,rightQuad,quad,slice,unrow,row,coord,CQ,
      Matrix.vecMul,dotProduct,Fin.sum_univ_four,Matrix.det_fin_two,pow_two]

end LocalLift

end TwoMarked

#print axioms TwoMarked.LocalLift.Represents.soluble
