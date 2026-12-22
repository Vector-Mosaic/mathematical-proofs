import TransferenceQuarticEstimate

/-! # Elementary transporter bound for a pair of binary quartics -/

namespace TwoMarked.QuarticGap
variable {K : Type} [NormedField K]

theorem coeff_flip {C : ℝ} {f : Q K} (hf : CoeffBound f C) : CoeffBound (flip f) C :=
  ⟨hf.2.2.2.2, hf.2.2.2.1, hf.2.2.1, hf.2.1, hf.1⟩

variable {C : ℝ} {m : Orbit.Small K} {f g : Q K}

variable [CharZero K]

private theorem first_row (h : Transforms m f g) (hd : m.det ≠ 0)
    (hf : CoeffBound f C) (hg : CoeffBound g C) (j : Fin 2)
    (hmax : ∀ i k, ‖m i k‖ ≤ ‖m 0 j‖) :
    ‖disc f‖ * ‖m 0 j‖^4 ≤ (10 : ℝ)^12 * C^6 * ‖m.det‖^2 := by
  fin_cases j
  · exact pivot_norm_bound h hd hf hg hmax
  · have hh := pivot_norm_bound (h.col) (by rw [colSwap_det]; exact neg_ne_zero.mpr hd)
      (coeff_flip hf) hg (by intro i k; fin_cases i <;> fin_cases k <;> exact hmax _ _)
    rw [flip_disc, colSwap_det, norm_neg] at hh
    exact hh

private theorem largest_entry (h : Transforms m f g) (hd : m.det ≠ 0)
    (hf : CoeffBound f C) (hg : CoeffBound g C) (i j : Fin 2)
    (hmax : ∀ k l, ‖m k l‖ ≤ ‖m i j‖) :
    ‖disc f‖ * ‖m i j‖^4 ≤ (10 : ℝ)^12 * C^6 * ‖m.det‖^2 := by
  fin_cases i
  · exact first_row h hd hf hg j hmax
  · have hrow : rowSwap m 0 j = m 1 j := by fin_cases j <;> rfl
    have hh := first_row (h.row) (by rw [rowSwap_det]; exact neg_ne_zero.mpr hd)
      hf (coeff_flip hg) j (by rw [hrow]; intro k l; fin_cases k <;> fin_cases l <;> exact hmax _ _)
    rw [rowSwap_det, norm_neg, hrow] at hh
    exact hh

/-- Uniform bound for any matrix carrying one bounded quartic to another.
The leading coefficient can be recovered from the value at one row,
and the cubic coefficient from a first difference after shearing. -/
theorem entry_bound (h : Transforms m f g) (hd : m.det ≠ 0)
    (hf : CoeffBound f C) (hg : CoeffBound g C) (i j : Fin 2) :
    ‖disc f‖ * ‖m i j‖^4 ≤ (10 : ℝ)^12 * C^6 * ‖m.det‖^2 := by
  obtain ⟨⟨k,l⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun z : Fin 2 × Fin 2 => ‖m z.1 z.2‖) Finset.univ_nonempty
  have hmax (a b : Fin 2) : ‖m a b‖ ≤ ‖m k l‖ := hm (a,b) (Finset.mem_univ _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hmax i j) 4)
    (norm_nonneg _)).trans (largest_entry h hd hf hg k l hmax)

end TwoMarked.QuarticGap

#print axioms TwoMarked.QuarticGap.entry_bound

