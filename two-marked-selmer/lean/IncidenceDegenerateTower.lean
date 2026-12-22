import IncidenceDegenerateField

/-! # Parameter towers for exceptional flags -/


noncomputable section
open Cardinal Set
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace TwoMarked.Incidence.Geometric
namespace Degenerate

variable {K : Type} [Field K] [CharZero K] {ι : Type}

abbrev extend (E : IntermediateField ℚ K) (x : ι → K) : IntermediateField ℚ K :=
  (span E x).restrictScalars ℚ

theorem prior (E : IntermediateField ℚ K) (x : ι → K) : E ≤ extend E x := by
  intro z hz
  exact (span E x).algebraMap_mem ⟨z,hz⟩

theorem fresh (E : IntermediateField ℚ K) (x : ι → K) (i : ι) :
    x i ∈ extend E x := gen E x i

set_option synthInstance.maxHeartbeats 200000 in
theorem extend_degree (E : IntermediateField ℚ K) (x : ι → K) :
    Algebra.trdeg ℚ (extend E x) = Algebra.trdeg ℚ E + Algebra.trdeg E (span E x) :=
  (trdeg_add_eq ℚ E (A := span E x)).symm

theorem sub_degree {E F : IntermediateField ℚ K} (h : E ≤ F) :
    Algebra.trdeg ℚ E ≤ Algebra.trdeg ℚ F :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h)

theorem two_zeros (a : Fin 6 → K) {i j : Fin 6} (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0) :
    Algebra.trdeg ℚ (span ℚ a) ≤ 4 := by
  let A := (Finset.univ.erase i).erase j
  let f : A → K := fun k => a k.val
  have hs : span ℚ a ≤ span ℚ f := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨k,rfl⟩
    by_cases e : k = i
    · rw [e,hi]
      exact (span ℚ f).zero_mem
    by_cases d : k = j
    · rw [d,hj]
      exact (span ℚ f).zero_mem
    exact gen ℚ f ⟨k,by simp [A,e,d]⟩
  apply (sub_degree hs).trans
  apply (degree_le ℚ f).trans
  have hm : j ∈ Finset.univ.erase i := by simp [Ne.symm hij]
  rw [Cardinal.mk_coe_finset]
  simp [A,Finset.card_erase_of_mem hm]


end Degenerate
end TwoMarked.Incidence.Geometric
