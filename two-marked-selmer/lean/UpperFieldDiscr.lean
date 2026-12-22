import UpperFieldTrace

/-! # The field discriminant divides the monic cubic discriminant -/

noncomputable section
open scoped Classical NumberField Matrix
open NumberField Module Algebra IntermediateField Polynomial
namespace TwoMarked.UpperBound

variable (K : Type) [Field K] [NumberField K]

theorem power_discr (hK : finrank ℚ K = 3) (P : Cubic ℤ) (hm : P.a = 1)
    (u : K) (hroot : aeval u P.toPoly = 0) (hgen : ℚ⟮u⟯ = ⊤) :
    Algebra.discr ℚ ![1,u,u^2] = (P.discr : ℚ) := by
  have ht₀ : Algebra.trace ℚ K 1 = 3 := by
    simpa [hK] using (Algebra.trace_algebraMap (S := K) (1 : ℚ))
  obtain ⟨ht₁,ht₂⟩ := power_traces K hK P hm u hroot hgen
  have he := eval_relation K P hm u hroot
  have hu₃ : u^3 = -P.b • (u^2) - P.c • u - P.d • (1 : K) := by
    simp only [zsmul_eq_mul, Int.cast_neg]
    linear_combination he
  have hu₄ : u^4 = -P.b • (u^3) - P.c • (u^2) - P.d • u := by
    simp only [zsmul_eq_mul, Int.cast_neg]
    linear_combination u * he
  rw [Algebra.discr_def, Matrix.det_fin_three]
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, show (![1,u,u^2] : Fin 3 → K) 2 = u^2 by rfl, mul_one, one_mul,
    show u*u = u^2 by ring, show u^2*u = u^3 by ring,
    show u*u^2 = u^3 by ring, show u^2*u^2 = u^4 by ring,
    hu₄,hu₃,map_sub,map_zsmul,ht₀,ht₁,ht₂,Cubic.discr,hm]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem cubic_discr (hK : finrank ℚ K = 3) (P : Cubic ℤ) (hm : P.a = 1)
    (u : K) (hroot : aeval u P.toPoly = 0) (hgen : ℚ⟮u⟯ = ⊤) :
    NumberField.discr K ∣ P.discr := by
  have hi : IsIntegral ℤ u := ⟨P.toPoly,Cubic.monic_of_a_eq_one hm,hroot⟩
  let t : 𝓞 K := ⟨u,hi⟩
  let v : Fin 3 → 𝓞 K := ![1,t,t^2]
  have hv : (fun i => (v i : K)) = ![1,u,u^2] := by
    funext i
    fin_cases i <;> rfl
  have he : Algebra.discr ℤ v = P.discr := by
    apply Int.cast_injective (α := ℚ)
    rw [discr_cast, hv, power_discr K hK P hm u hroot hgen]
  exact he ▸ discr_dvd K hK v

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.cubic_discr
