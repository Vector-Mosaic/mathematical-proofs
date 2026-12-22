import Mathlib
import TransferenceEndpoint

/-! A Galois-invariant projective line descends to a primitive integral
row. The denominator and numerator in lowest terms give its first row,
and the Bézout relation gives the unimodular completion. -/
noncomputable section
namespace TwoMarked.Incidence.Geometric

variable {K : Type} [Field K] [CharZero K] [IsGalois ℚ K]

/-- This includes the projective point at infinity. -/
theorem primitive_row (x : Fin 2 → K) (hx : x ≠ 0)
    (hσ : ∀ σ : K ≃ₐ[ℚ] K, x 0 * σ (x 1) - x 1 * σ (x 0) = 0) :
    ∃ v w : Flags.Row, Flags.wedge v w = 1 ∧
      ∃ c : K, c ≠ 0 ∧ ∀ j, (v j : K) = c * x j := by
  by_cases hz : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h
      exact hx (by funext j; fin_cases j <;> simp [hz,h])
    refine ⟨![0,1],![-1,0],by norm_num [Flags.wedge],(x 1)⁻¹,inv_ne_zero h1,?_⟩
    intro j
    fin_cases j <;> simp [hz,h1]
  have hfix : x 1 / x 0 ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have hn : σ (x 0) ≠ 0 := by simpa using σ.injective.ne hz
    rw [map_div₀,div_eq_div_iff hn hz,mul_comm (σ (x 1))]
    exact sub_eq_zero.mp (hσ σ)
  obtain ⟨q,hq⟩ := hfix
  have he : (q.num : K) / (q.den : K) = x 1 / x 0 := by
    rw [← Rat.cast_def,← hq];rfl
  have hd : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
  obtain ⟨a,b,hab⟩ := q.isCoprime_num_den
  refine ⟨![q.den,q.num],![-a,b],?_,(q.den : K) / x 0,div_ne_zero hd hz,?_⟩
  · simp only [Flags.wedge,Matrix.cons_val_zero,Matrix.cons_val_one]
    linear_combination hab
  · intro j
    fin_cases j
    · simp [hz]
    · change (q.num : K) = (q.den : K) / x 0 * x 1
      rw [div_mul_eq_mul_div,eq_div_iff hz,mul_comm (q.den : K)]
      exact (div_eq_div_iff hd hz).mp he

end TwoMarked.Incidence.Geometric
#print axioms TwoMarked.Incidence.Geometric.primitive_row
