import IncidenceGeometric

/-! Appending a linear combination of the four rows to the last row
and the same combination of columns to the last column preserves
the determinant. This is the effect of changing completions. -/

noncomputable section
namespace TwoMarked.Incidence.Border

open Geometric Matrix

variable {K : Type} [CommRing K]

def tri (s : Fin 4 → K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => K)
    (Fin.lastCases (motive := fun _ => K) 1 s j)
    (fun k => if k.castSucc = j then 1 else 0) i

@[simp] theorem tri_cast (s : Fin 4 → K) (i : Fin 4) (j : Fin 5) :
    tri s i.castSucc j = if i.castSucc = j then 1 else 0 := by
  simp only [tri, of_apply, Fin.lastCases_castSucc]

theorem tri_last (s : Fin 4 → K) (i : Fin 4) : tri s (Fin.last 4) i.castSucc = s i := by
  simp only [tri, of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]

theorem tri_one (s : Fin 4 → K) : tri s (Fin.last 4) (Fin.last 4) = 1 := by
  simp only [tri, of_apply, Fin.lastCases_last]

theorem tri_det (s : Fin 4 → K) : (tri s).det = 1 := by
  have hl : (tri s).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    cases i using Fin.lastCases
    · exact False.elim ((not_lt_of_ge (Fin.le_last j)) hij)
    · rw [tri_cast, ite_eq_right (ne_of_lt hij)]
  rw [det_of_isLowerTriangular _ hl, Fin.prod_univ_castSucc, tri_one]
  simp

theorem left_cast (s : Fin 4 → K) (A : Matrix (Fin 5) (Fin 5) K)
    (i : Fin 4) (j : Fin 5) : (tri s * A) i.castSucc j = A i.castSucc j := by
  simp [Matrix.mul_apply]

theorem right_cast (s : Fin 4 → K) (A : Matrix (Fin 5) (Fin 5) K)
    (i : Fin 5) (j : Fin 4) : (A * (tri s)ᵀ) i j.castSucc = A i j.castSucc := by
  simp [Matrix.mul_apply]

theorem left_last (s : Fin 4 → K) (A : Matrix (Fin 5) (Fin 5) K) (j : Fin 5) :
    (tri s * A) (Fin.last 4) j =
      A (Fin.last 4) j + ∑ k : Fin 4, s k * A k.castSucc j := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [tri_last, tri_one, one_mul, add_comm]

theorem right_last (s : Fin 4 → K) (A : Matrix (Fin 5) (Fin 5) K) (i : Fin 5) :
    (A * (tri s)ᵀ) i (Fin.last 4) =
      A i (Fin.last 4) + ∑ k : Fin 4, A i k.castSucc * s k := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [transpose_apply, tri_last, tri_one, mul_one, add_comm]

variable {R : Type} [CommRing R] [Algebra R K]
variable (B : Fin 16 → R) (v w : Geometric.Frame K) (s : Fin 4 → K)

theorem left_bottom (j : Fin 4) :
    (tri s * border B v w) (Fin.last 4) j.castSucc =
      n B v w j + (M B v w *ᵥ s) j := by
  rw [left_last, border_last_cast]
  simp only [border_cast_cast, mulVec, dotProduct]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [M_comm, mul_comm])

theorem bottom_right :
    (tri s * border B v w * (tri s)ᵀ) (Fin.last 4) (Fin.last 4) =
      2*t B v w + 2*dotProduct (n B v w) s + dotProduct s (M B v w *ᵥ s) := by
  rw [right_last, left_last]
  simp only [border_last_last, border_cast_last, left_bottom, dotProduct, add_mul,
    Finset.sum_add_distrib]
  have h (f : Fin 4 → K) : ∑ k, s k * f k = ∑ k, f k * s k :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [h (n B v w), h (M B v w *ᵥ s)]
  ring

theorem congruence
    (hm : M B v (shift v w s) = M B v w)
    (hn : n B v (shift v w s) = n B v w + M B v w *ᵥ s)
    (ht : 2*t B v (shift v w s) =
      2*t B v w + 2*dotProduct (n B v w) s + dotProduct s (M B v w *ᵥ s)) :
    border B v (shift v w s) = tri s * border B v w * (tri s)ᵀ := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · rw [border_last_last, bottom_right, ht]
  · rw [border_last_cast, right_cast, left_bottom, hn, Pi.add_apply]
  · rw [border_cast_last, right_last, left_cast, border_cast_last, hn, Pi.add_apply]
    simp only [left_cast, border_cast_cast, mulVec, dotProduct]
  · rw [border_cast_cast, right_cast, left_cast, border_cast_cast, hm]

end TwoMarked.Incidence.Border

#print axioms TwoMarked.Incidence.Border.congruence
