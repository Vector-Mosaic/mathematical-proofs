import IncidenceGramSchurBasic

/-! # The three minors of the shifted Gram matrix

Retaining the first two rows and columns gives the Schur equations without
division. This calculation therefore needs no hypotheses on the leading
block. -/
noncomputable section
namespace TwoMarked.Incidence.Gram.Schur

variable {K : Type} [Field K]

private theorem minor {Y : Orbit.Mat K} (hr : Y.rank ≤ 2) (i j : Fin 4) :
    (Y.submatrix ![0, 1, i] ![0, 1, j]).det = 0 := by
  by_contra hn
  have h := Y.rank_submatrix_le ![0, 1, i] ![0, 1, j]
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)),
    Fintype.card_fin] at h
  omega

theorem leading {X : IMat} {s : K} (hr : (shift X s).rank ≤ 2) :
    (dot (X 0) (X 0) : K) * s ^ 2 + 2 * gamma (X 0) (X 1) (X 2) * s =
      (D0 (X 0) (X 1) (X 2) (X 2) : K) := by
  have h := minor hr 2 2
  rw [Matrix.det_fin_three] at h
  simp [shift_entry, Orbit.J, D0, delta, alpha, gamma, dot_comm] at h ⊢
  linear_combination -h

theorem mixed {X : IMat} {s : K} (hr : (shift X s).rank ≤ 2) :
    (D0 (X 0) (X 1) (X 2) (X 3) : K) +
      ((alpha (X 0) (X 1) (X 2) - gamma (X 0) (X 1) (X 3) : ℤ) : K) * s +
      ((-dot (X 0) (X 1) : ℤ) : K) * s ^ 2 = 0 := by
  have h := minor hr 2 3
  rw [Matrix.det_fin_three] at h
  simp [shift_entry, Orbit.J, D0, delta, alpha, gamma, dot_comm] at h ⊢
  linear_combination h

theorem trailing {X : IMat} {s : K} (hr : (shift X s).rank ≤ 2) :
    (D0 (X 0) (X 1) (X 3) (X 3) : K) +
      ((2 * alpha (X 0) (X 1) (X 3) : ℤ) : K) * s +
      ((-dot (X 1) (X 1) : ℤ) : K) * s ^ 2 = 0 := by
  have h := minor hr 3 3
  rw [Matrix.det_fin_three] at h
  simp [shift_entry, Orbit.J, D0, delta, alpha, gamma, dot_comm] at h ⊢
  linear_combination h

end TwoMarked.Incidence.Gram.Schur
