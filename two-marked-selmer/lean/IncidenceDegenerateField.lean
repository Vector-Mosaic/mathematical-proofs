import Mathlib

/-! # Dimension bounds from one nonzero relation among generators -/

noncomputable section
open Cardinal Set
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace TwoMarked.Incidence.Geometric
namespace Degenerate

variable {K : Type} [Field K] (F : Type) [Field F] [Algebra F K]
  {ι : Type}

abbrev span (x : ι → K) := IntermediateField.adjoin F (range x)

theorem gen (x : ι → K) (i : ι) : x i ∈ span F x :=
  IntermediateField.subset_adjoin F _ (mem_range_self _)

theorem degree (x : ι → K) :
    Algebra.trdeg F (span F x) = Algebra.trdeg F (Algebra.adjoin F (range x)) := by
  rw [← trdeg_add_eq F (Algebra.adjoin F (range x)),
    trdeg_eq_zero (R := Algebra.adjoin F (range x)),add_zero]

theorem degree_le (x : ι → K) : Algebra.trdeg F (span F x) ≤ #ι := by
  rw [degree,Algebra.adjoin_range_eq_range_aeval]
  exact (trdeg_le_of_surjective _ (MvPolynomial.aeval (R := F) x).rangeRestrict_surjective).trans_eq
    (by simp)

theorem degree_full (x : ι → K) [Finite ι] (h : #ι ≤ Algebra.trdeg F (span F x)) :
    AlgebraicIndependent F x := by
  let A := Algebra.adjoin F (range x)
  let y : ι → A := fun i => ⟨x i,Algebra.subset_adjoin (mem_range_self _)⟩
  have hy : Algebra.adjoin F (range y) = ⊤ := by
    apply Subalgebra.map_injective (f := A.val) Subtype.val_injective
    rw [AlgHom.map_adjoin,← Set.range_comp,Algebra.map_top,Subalgebra.range_val]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) A := by
    rw [hy]
    exact ⟨fun a => isAlgebraic_algebraMap (A := A)
      (⟨a,Algebra.mem_top⟩ : (⊤ : Subalgebra F A))⟩
  rw [degree] at h
  have hi := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F y h
  exact hi.1.map (f := A.val) Subtype.val_injective.injOn

theorem degree_drop {n : ℕ} (x : Fin (n+1) → K) (h : ¬ AlgebraicIndependent F x) :
    Algebra.trdeg F (span F x) ≤ n := by
  apply Cardinal.lt_natCast_add_one_iff.mp
  rw [← Nat.cast_succ, ← Cardinal.mk_fin]
  exact lt_of_not_ge (h ∘ degree_full F x)

end Degenerate
end TwoMarked.Incidence.Geometric
