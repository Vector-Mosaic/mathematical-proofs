module

public import Mathlib

@[expose] public section

/-!
# Principal ideal norms modulo factors of a quadratic discriminant

The discriminant of the integral pair (1, x) is both the trace squared
minus four times the norm and an integral square times the field
discriminant. In the imaginary case this also fixes the sign of the norm.
-/

namespace PrimeTwists.CMPrincipal

open scoped NumberField
open Module Matrix

variable (K : Type) [Field K] [NumberField K]

omit [NumberField K] in
/-- The trace matrix of (1, x) expressed using the multiplication matrix of x. -/
theorem discr_pair (b : Basis (Fin 2) ℤ (𝓞 K)) (x : 𝓞 K) :
    Algebra.discr ℤ ![1, x] =
      Algebra.trace ℤ (𝓞 K) x ^ 2 - 4 * Algebra.norm ℤ x := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, mul_one, Algebra.trace_eq_matrix_trace b,
    Algebra.norm_eq_matrix_det b, map_one, map_mul, Matrix.trace_fin_two,
    Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq]
  ring

/-- The pair need not be a basis or even linearly independent. -/
theorem discr_factor (hK : finrank ℚ K = 2) (x : 𝓞 K) :
    ∃ t : ℤ, Algebra.trace ℤ (𝓞 K) x ^ 2 - 4 * Algebra.norm ℤ x =
      t ^ 2 * NumberField.discr K := by
  let b := finBasisOfFinrankEq ℤ (𝓞 K) ((NumberField.RingOfIntegers.rank K).trans hK)
  refine ⟨(b.toMatrix ![1, x]).det, ?_⟩
  have h := Algebra.discr_of_matrix_vecMul b (b.toMatrix ![1, x])
  rwa [Basis.toMatrix_map_vecMul, NumberField.discr_eq_discr K, discr_pair K b] at h

theorem norm_nonneg (hK : finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    (x : 𝓞 K) : 0 ≤ Algebra.norm ℤ x := by
  obtain ⟨t, ht⟩ := discr_factor K hK x
  have hs := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hneg.le
  linarith [sq_nonneg (Algebra.trace ℤ (𝓞 K) x)]

/-- Four times the absolute norm of a principal ideal is a square
modulo every divisor of the imaginary quadratic discriminant. -/
theorem principal_norm (hK : finrank ℚ K = 2) (hneg : NumberField.discr K < 0)
    (D : ℤ) (hD : D ∣ NumberField.discr K) (I : Ideal (𝓞 K)) (hI : Submodule.IsPrincipal I) :
    ∃ a : ℤ, (4 : ℤ) * (Ideal.absNorm I : ℤ) ≡ a ^ 2 [ZMOD D] := by
  let x := Submodule.IsPrincipal.generator I
  obtain ⟨t, ht⟩ := discr_factor K hK x
  have hn : (Ideal.absNorm I : ℤ) = Algebra.norm ℤ x := by
    rw [← Ideal.span_singleton_generator I, Ideal.absNorm_span_singleton, Int.natCast_natAbs]
    exact abs_of_nonneg (norm_nonneg K hK hneg x)
  refine ⟨Algebra.trace ℤ (𝓞 K) x, ?_⟩
  rw [hn, Int.modEq_iff_dvd, ht]
  exact dvd_mul_of_dvd_right hD _

#print axioms discr_pair
#print axioms discr_factor
#print axioms norm_nonneg
#print axioms principal_norm

end PrimeTwists.CMPrincipal
