import IncidenceDegenerateField
import IncidenceGeometricExpansion

/-! # Recovering the original tensor from its adapted coefficients -/


noncomputable section
open Cardinal Set
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace TwoMarked.Incidence.Geometric
namespace Degenerate

variable {K : Type} [Field K] {B : Fin 16 → K} {v w : Frame K}

theorem value_unit (a : Fin 4 → Fin 2) :
    value B (fun i => unit (a i) : Frame K) = B (Flags.index a) := by
  unfold value
  rw [Finset.sum_eq_single a]
  · simp [unit]
  · intro b _ hba
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hba
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show unit (a i) (b i) = (0:K)
      from ite_eq_right hi),mul_zero]
  · simp

variable [CharZero K] (E : IntermediateField ℚ K)

theorem unit_normal (hn : Normal v w) (hz : ∀ i, v i 1 ∈ E) (i : Fin 4) (a : Fin 2) :
    ∃ c d : K, c ∈ E ∧ d ∈ E ∧ ∀ j, unit a j = c * v i j + d * w i j := by
  have h (j : Fin 2) : unit a j ∈ E := by
    unfold unit
    split
    · exact E.one_mem
    · exact E.zero_mem
  rcases hn i with ⟨hv,hw⟩ | ⟨hv,hw⟩
  · refine ⟨unit a 0,unit a 1 - unit a 0 * v i 1,h 0,E.sub_mem (h 1)
      (E.mul_mem (h 0) (hz i)),?_⟩
    intro j
    fin_cases j <;> simp [hv,hw]
  · refine ⟨unit a 1,unit a 0,h 1,h 0,?_⟩
    intro j
    fin_cases j <;> simp [hv,hw]

theorem invert (hn : Normal v w) (hz : ∀ i, v i 1 ∈ E)
    (he : ∀ I, coeff B v w I ∈ E) :
    IntermediateField.adjoin ℚ (range B) ≤ E := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨k,rfl⟩
  obtain ⟨a,rfl⟩ := Flags.index.surjective k
  choose c d hc hd h using fun i => unit_normal E hn hz i (a i)
  rw [← value_unit (B := B) a, value_adapted B v w c d h]
  apply E.sum_mem
  intro I _
  exact E.mul_mem (E.mul_mem (he I) (E.prod_mem (fun i _ => hd i)))
    (E.prod_mem (fun i _ => hc i))


end Degenerate
end TwoMarked.Incidence.Geometric
