import UpperField

/-! # Specialization to roots in a given cubic extension -/

noncomputable section
open scoped Classical NumberField Matrix
open NumberField Module IntermediateField Polynomial
namespace TwoMarked.UpperBound

variable (K : Type) [Field K] [NumberField K]

theorem generates_of_irreducible (hK : finrank ℚ K = 3) (P : Cubic ℤ) (hm : P.a = 1)
    (hirr : Irreducible (P.toPoly.map (algebraMap ℤ ℚ))) (u : K)
    (hroot : aeval u P.toPoly = 0) : ℚ⟮u⟯ = ⊤ := by
  apply IntermediateField.eq_of_le_of_finrank_eq le_top
  have heval : aeval u (P.toPoly.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap, hroot]
  have hmon := Cubic.monic_of_a_eq_one hm
  rw [IntermediateField.finrank_top',hK,
    IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral u),
    ← minpoly.eq_of_irreducible_of_monic hirr heval (hmon.map _), hmon.natDegree_map]
  exact Cubic.natDegree_of_a_ne_zero (by rw [hm]; decide)

theorem discr_of_irreducible (hK : finrank ℚ K = 3) (P : Cubic ℤ) (hm : P.a = 1)
    (hirr : Irreducible (P.toPoly.map (algebraMap ℤ ℚ))) (u : K)
    (hroot : aeval u P.toPoly = 0) :
    NumberField.discr K ∣ P.discr ∧ (NumberField.discr K).natAbs ≤ P.discr.natAbs := by
  have hgen := generates_of_irreducible K hK P hm hirr u hroot
  have hd := cubic_discr K hK P hm u hroot hgen
  exact ⟨hd, Int.natAbs_le_of_dvd_ne_zero hd (cubic_discr_ne K hK P hm u hroot hgen)⟩

theorem original_generates (hK : finrank ℚ K = 3) {x : Label} (hn : ¬ Reducible x)
    {z : K} (hz : cubic x z = 0) : ℚ⟮z⟯ = ⊤ := by
  apply IntermediateField.eq_of_le_of_finrank_eq le_top
  rw [IntermediateField.finrank_top',hK,root_degree hn hz]

abbrev rootElement (z : AlgebraicClosure ℚ) : ℚ⟮z⟯ :=
  ⟨z,mem_adjoin_simple_self _ _⟩

theorem rootElement_spec {x : Label} {z : AlgebraicClosure ℚ} (hz : cubic x z = 0) :
    cubic x (rootElement z) = 0 := by
  apply ℚ⟮z⟯.val.injective
  change ℚ⟮z⟯.val (cubic x (rootElement z)) = ℚ⟮z⟯.val 0
  rw [← eval_equation,← aeval_algHom_apply, map_zero, eval_equation]
  exact hz

end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.discr_of_irreducible
