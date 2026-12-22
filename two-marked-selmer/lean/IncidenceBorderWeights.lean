import IncidenceAccidentalHeight

/-! A unit-area completion of an integral line can be made perpendicular.
Its length is then the reciprocal of the length of the primitive vector. -/

noncomputable section
namespace TwoMarked.Incidence.Border

open Flags Transference Finset Matrix

variable {v w : Inputs}

/-- The perpendicular completion over the reals. -/
def perp (v : Inputs) (i : Fin 4) (j : Fin 2) : ℝ :=
  ![-(v i 1 : ℝ), (v i 0 : ℝ)] j / lineNorm (v i)^2

/-- Subtract the parallel projection from the second vector. -/
def shear (v w : Inputs) (i : Fin 4) : ℝ :=
  -((v i 0 : ℝ)*w i 0 + (v i 1 : ℝ)*w i 1) / lineNorm (v i)^2

theorem norm_sq (u : Flags.Row) :
    lineNorm u ^ 2 = (u 0 : ℝ)^2 + (u 1 : ℝ)^2 :=
  Real.sq_sqrt (by positivity)

theorem norm_pos (u : Flags.Row) (hu : u ≠ 0) : 0 < lineNorm u :=
  lt_of_lt_of_le zero_lt_one (Accidental.line_ge_one hu)

theorem nonzero (hw : ∀ i, Flags.wedge (v i) (w i) = 1) (i) : v i ≠ 0 := by
  intro hz
  have h := hw i
  simp [hz, Flags.wedge] at h

theorem height_pos (hv : ∀ i, v i ≠ 0) : 0 < flagHeight v :=
  Finset.prod_pos (fun i _ => norm_pos _ (hv i))

theorem perp_eq (hw : ∀ i, Flags.wedge (v i) (w i) = 1) (i : Fin 4) (j : Fin 2) :
    perp v i j = (w i j : ℝ) + shear v w i * v i j := by
  have hp := norm_pos _ (nonzero hw i)
  have he : (v i 0 : ℝ)*w i 1 - (v i 1 : ℝ)*w i 0 = 1 := by exact_mod_cast hw i
  unfold perp shear
  field_simp
  rw [norm_sq]
  fin_cases j
  · change -(v i 1 : ℝ) = _
    linear_combination (norm := ring!) (v i 1 : ℝ) * he
  · change (v i 0 : ℝ) = _
    linear_combination (norm := ring!) -(v i 0 : ℝ) * he

theorem perp_bound (hv : ∀ i, v i ≠ 0) (i : Fin 4) (j : Fin 2) :
    |perp v i j| * lineNorm (v i) ≤ 1 := by
  have hp := norm_pos _ (hv i)
  rw [perp, abs_div, abs_of_pos (pow_pos hp _), div_mul_eq_mul_div, div_le_iff₀ (pow_pos hp _),
    one_mul, sq]
  apply mul_le_mul_of_nonneg_right _ hp.le
  fin_cases j
  · simpa using Accidental.coordinate (v i) 1
  · simpa using Accidental.coordinate (v i) 0

def weight (v : Inputs) : Fin 5 → ℝ :=
  Fin.lastCases 1 (fun i => lineNorm (v i)^2)

theorem weight_pos (hv : ∀ i, v i ≠ 0) (i : Fin 5) : 0 < weight v i := by
  cases i using Fin.lastCases
  · simp only [weight, Fin.lastCases_last, zero_lt_one]
  · rename_i j
    simp only [weight, Fin.lastCases_castSucc]
    exact pow_pos (norm_pos _ (hv j)) _

theorem weight_prod (v : Inputs) : ∏ i, weight v i = flagHeight v ^ 2 := by
  rw [Fin.prod_univ_castSucc]
  simp only [weight, flagHeight, prod_pow, Fin.lastCases_castSucc, Fin.lastCases_last, mul_one]

/-- Bounds are stated with the height on the left so a coordinatewise
product estimate applies before any division. -/
theorem det_bound (hv : ∀ i, v i ≠ 0) {R : ℝ} (A : Matrix (Fin 5) (Fin 5) ℝ)
    (hA : ∀ i j, |A i j| * flagHeight v ≤ R * (weight v i * weight v j))
    (n : ℤ) (hn : n ≠ 0) (he : A.det = (n : ℝ)) :
    flagHeight v ≤ 120 * R^5 := by
  let Y : Matrix (Fin 5) (Fin 5) ℝ := of (fun i j => A i j / (weight v i * weight v j))
  have hp := weight_pos hv
  have hY (i j) : |Y i j| ≤ R / flagHeight v := by
    have hh := mul_pos (hp i) (hp j)
    rw [show Y i j = A i j / (weight v i * weight v j) from rfl,
      abs_div, abs_of_pos hh, div_le_div_iff₀ hh (height_pos hv)]
    exact hA i j
  have hm : diagonal (weight v) * Y * diagonal (weight v) = A := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, show Y i j = A i j /
      (weight v i * weight v j) from rfl]
    have hi := hp i
    have hj := hp j
    field_simp
  exact bordered_height (height_pos hv) _ (weight_prod v) Y hY n hn (by rw [hm,he])

end TwoMarked.Incidence.Border
