import OrbitFiber

/-! Classification by the oriented orthogonal group over the algebraic closure. -/
open Matrix hiding J
open Polynomial
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [Field K]

/-- The two copies of the special orthogonal group for the determinant pairing. -/
def special (U : Mat K) : Prop := Uᵀ * J * U = J ∧ U.det = 1

theorem column_frame (A : Mat K) (e : Fin 4 → K) (hi : Function.Injective e)
    (hr : ∀ i, A.charpoly.IsRoot (e i)) :
    ∃ V : Mat K, IsUnit V.det ∧ A * V = V * diagonal e := by
  have h (i : Fin 4) : Module.End.HasEigenvalue A.toLin' (e i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hr i
  choose v hv using fun i => (h i).exists_hasEigenvector
  let V : Mat K := Matrix.of fun i j => v j i
  have hiV : LinearIndependent K V.col := Module.End.eigenvectors_linearIndependent' A.toLin' e hi v hv
  refine ⟨V,(Matrix.isUnit_iff_isUnit_det V).mp (Matrix.linearIndependent_col_iff_isUnit.mp hiV),?_⟩
  ext i j
  have h' := congrFun (hv j).apply_eq_smul i
  rw [Matrix.mul_diagonal, mul_comm]
  exact h'

theorem diag_of_commute {M : Mat K} {e : Fin 4 → K} (hi : Function.Injective e)
    (h : diagonal e * M = M * diagonal e) :
    M = diagonal (fun i => M i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  rw [diagonal_apply_ne _ hij]
  have h' := congrArg (fun A => A i j) h
  simp only [diagonal_mul, mul_diagonal] at h'
  apply (mul_eq_zero.mp (show (e i - e j) * M i j = 0 by
    rw [sub_mul, h', mul_comm (e j), sub_self])).resolve_left
  exact sub_ne_zero.mpr (hi.ne hij)

theorem orthogonal_frame (B V : Mat K) {e : Fin 4 → K} (hi : Function.Injective e)
    (h : gram B * V = V * diagonal e) :
    Vᵀ * J * V = diagonal (fun i => (Vᵀ * J * V : Mat K) i i) := by
  apply diag_of_commute hi
  have ht := congrArg Matrix.transpose h
  rw [transpose_mul, transpose_mul, diagonal_transpose] at ht
  calc
    _ = (diagonal e * Vᵀ) * J * V := by simp only [Matrix.mul_assoc]
    _ = Vᵀ * ((gram B)ᵀ * J) * V := by rw [← ht, Matrix.mul_assoc Vᵀ]
    _ = Vᵀ * J * (gram B * V) := by rw [gram_symm]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc]

theorem frame_rescale {A V : Mat K} {e : Fin 4 → K}
    (h : A * V = V * diagonal e) (d : Fin 4 → K) :
    A * (V * diagonal d) = V * diagonal d * diagonal e := by
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  simp only [mul_comm (e _)]

theorem reweight {V : Mat K} {q : Fin 4 → K} (d : Fin 4 → K)
    (h : Vᵀ * J * V = diagonal q) (hd : ∀ i, d i ^ 2 * q i = 1) :
    (V * diagonal d)ᵀ * J * (V * diagonal d) = 1 := by
  rw [transpose_mul, diagonal_transpose]
  calc
    _ = diagonal d * (Vᵀ * J * V) * diagonal d := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [mul_right_comm, ← sq, hd]

theorem orient {A V : Mat K} {e : Fin 4 → K}
    (h : A * V = V * diagonal e) (hv : Vᵀ * J * V = 1) :
    ∃ U : Mat K, Uᵀ * J * U = 1 ∧ U.det = 1 ∧ A * U = U * diagonal e := by
  have hdet := congrArg Matrix.det hv
  rw [det_mul, det_mul, det_transpose, det_J, mul_one, ← sq, det_one] at hdet
  rcases sq_eq_one_iff.mp hdet with hpos|hneg
  · exact ⟨V,hv,hpos,h⟩
  let d : Fin 4 → K := ![-1,1,1,1]
  refine ⟨V * diagonal d,?_,?_,frame_rescale h d⟩
  · apply reweight (q := fun _ => 1) d (by simpa using hv)
    intro i
    fin_cases i <;> norm_num [d]
  · rw [det_mul, hneg, det_diagonal, Fin.prod_univ_four]
    simp [d]

variable [IsAlgClosed K]

theorem root_order (A : Mat K) (h : A.charpoly.Separable) :
    ∃ e : Fin 4 → K, Function.Injective e ∧ ∀ i, A.charpoly.IsRoot (e i) := by
  classical
  let S := A.charpoly.roots.toFinset
  have hs : Fintype.card S = 4 := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots h),
      ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots]
    simp
  let f := (Fintype.equivFinOfCardEq hs).symm
  refine ⟨fun i => ↑(f i), Subtype.coe_injective.comp f.injective, ?_⟩
  intro i
  exact (mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp (f i).property)

theorem normalized_frame (B : Mat K) (e : Fin 4 → K) (hi : Function.Injective e)
    (hr : ∀ i, (gram B).charpoly.IsRoot (e i)) :
    ∃ V : Mat K, Vᵀ * J * V = 1 ∧ V.det = 1 ∧ gram B * V = V * diagonal e := by
  obtain ⟨V,hv,he⟩ := column_frame (gram B) e hi hr
  let q := fun i => (Vᵀ * J * V : Mat K) i i
  have ho : Vᵀ * J * V = diagonal q := orthogonal_frame B V hi he
  have hq : (∏ i, q i) ≠ 0 := by
    rw [← det_diagonal, ← ho, det_mul, det_mul, det_transpose, det_J]
    exact mul_ne_zero (mul_ne_zero hv.ne_zero one_ne_zero) hv.ne_zero
  choose d hd using fun i => IsAlgClosed.exists_pow_nat_eq (q i)⁻¹ (n := 2) (by decide)
  apply orient (frame_rescale he d)
  apply reweight d ho
  intro i
  rw [hd, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mp hq i (Finset.mem_univ _))]

end TwoMarked.Orbit
