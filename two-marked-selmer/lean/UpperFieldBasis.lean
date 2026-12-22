import Mathlib

/-! # Discriminants of integral triples in a cubic field -/

noncomputable section
open scoped Classical NumberField Matrix
open NumberField Module
namespace TwoMarked.UpperBound

variable (K : Type) [Field K] [NumberField K]

/-- The determinant of the integral change-of-coordinates matrix accounts
for the full index contribution. No hypothesis that v is a basis is needed. -/
theorem discr_square (hK : finrank ℚ K = 3) (v : Fin 3 → 𝓞 K) :
    ∃ i : ℤ, Algebra.discr ℤ v = i^2 * NumberField.discr K := by
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 3 :=
    Fintype.equivFinOfCardEq ((finrank_eq_card_basis (integralBasis K)).symm.trans hK)
  let b := (RingOfIntegers.basis K).reindex e
  refine ⟨(b.toMatrix v).det, ?_⟩
  have h := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rwa [Basis.toMatrix_map_vecMul, NumberField.discr_eq_discr] at h

theorem discr_dvd (hK : finrank ℚ K = 3) (v : Fin 3 → 𝓞 K) :
    NumberField.discr K ∣ Algebra.discr ℤ v := by
  obtain ⟨i,hi⟩ := discr_square K hK v
  rw [hi]
  exact dvd_mul_left _ _

/-- Transport the trace discriminant to the field for computation. -/
theorem discr_cast (v : Fin 3 → 𝓞 K) :
    (Algebra.discr ℤ v : ℚ) = Algebra.discr ℚ (fun i => (v i : K)) := by
  rw [Algebra.discr_def,Algebra.discr_def, Int.cast_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  exact (Algebra.trace_localization ℤ (Rₘ := ℚ) (Sₘ := K) (nonZeroDivisors ℤ)
    (v i * v j)).symm

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.discr_dvd
