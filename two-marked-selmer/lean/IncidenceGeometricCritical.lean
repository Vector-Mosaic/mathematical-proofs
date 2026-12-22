import IncidenceGeometricShift

/-! Isolated singular flags in the reciprocal chart. A zero of the
bordered determinant with invertible M would produce a second flag. -/
noncomputable section
namespace TwoMarked.Incidence.Geometric
open Finset Matrix
open scoped Classical
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {B : Fin 16 → R} {v w : Frame K}

theorem Adapted.shift (h : Adapted v w) (s : Fin 4 → K) : Adapted v (shift v w s) := by
  intro i
  convert h i using 1
  unfold Geometric.shift wedge
  ring

theorem Adapted.right_ne (h : Adapted v w) (i : Fin 4) : w i ≠ 0 := by
  intro he
  apply h i
  simp [wedge,he]

theorem singular_of_critical (h : Adapted v w) (hn : n B v w = 0)
    (ht : t B v w = 0) : Singular B w := by
  refine ⟨h.right_ne,fun i j => ?_⟩
  have hv : value B (Function.update w i (v i)) = 0 := by
    have hi : Function.update w i (v i) = select v w {i}ᶜ := by
      funext k
      by_cases hk : k = i <;> simp [select,hk]
    rw [hi]
    exact congrFun hn i
  have hw : value B (Function.update w i (w i)) = 0 := by
    simpa using (show value B w = 0 from ht)
  rw [value_update,Fin.sum_univ_two] at hv hw
  apply (mul_eq_zero.mp (show wedge (v i) (w i) * value B (Function.update w i (unit j)) = 0
    from ?_)).resolve_left (h i)
  unfold wedge
  fin_cases j
  · linear_combination (norm := ring!) w i 1 * hv - v i 1 * hw
  · linear_combination (norm := ring!) v i 0 * hw - w i 0 * hv

variable [CharZero K]

theorem Singular.shift_critical (h : Singular B v) (ha : Adapted v w) (s : Fin 4 → K)
    (he : M B v w *ᵥ s = - n B v w)
    (ht : dotProduct (n B v w) s + 2*t B v w = 0) :
    Singular B (shift v w s) := by
  apply singular_of_critical (ha.shift s)
  · rw [h.n_shift,he,add_neg_cancel]
  apply (mul_eq_zero.mp (show 2 * t B v (shift v w s) = 0 from ?_)).resolve_left
    (two_ne_zero (α := K))
  rw [h.t_shift,he,dotProduct_neg,dotProduct_comm s]
  linear_combination ht

theorem Singular.det_eq_zero (h : Singular B v) (ha : Adapted v w) (hu : Unique B v)
    (hL : L B v w = 0) : (M B v w).det = 0 := by
  obtain ⟨y,hy,hz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := border B v w)).mpr hL
  let u : Fin 4 → K := fun i => y i.castSucc
  let c := y (Fin.last 4)
  have he (i : Fin 4) : (M B v w *ᵥ u) i + n B v w i * c = 0 := by
    have hi := congrFun hz i.castSucc
    simp only [mulVec,dotProduct,Fin.sum_univ_castSucc (n := 4),border_cast_cast,
      border_cast_last,Pi.zero_apply] at hi
    exact hi
  have ht : dotProduct (n B v w) u + 2*t B v w * c = 0 := by
    have hi := congrFun hz (Fin.last 4)
    simp only [mulVec,dotProduct,Fin.sum_univ_castSucc (n := 4),border_last_cast,
      border_last_last,Pi.zero_apply] at hi
    exact hi
  by_cases hc : c = 0
  · apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨u,fun hh => hy ?_,funext fun i => by simpa [hc] using he i⟩
    funext i
    induction i using Fin.lastCases with
    | last => exact hc
    | cast i => exact congrFun hh i
  have hm : M B v w *ᵥ (c⁻¹ • u) = -n B v w := by
    rw [Matrix.mulVec_smul]
    funext i
    rw [Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
    field_simp
    linear_combination he i
  have hu' : dotProduct (n B v w) (c⁻¹ • u) + 2*t B v w = 0 := by
    rw [dotProduct_smul,smul_eq_mul]
    field_simp
    linear_combination ht
  exact False.elim (ha.shift _ 0 (hu _ (h.shift_critical ha _ hm hu') 0))

end TwoMarked.Incidence.Geometric
#print axioms TwoMarked.Incidence.Geometric.Singular.det_eq_zero
