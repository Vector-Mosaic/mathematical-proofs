module

public import PrimeTwists.Deligne
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section

noncomputable section
namespace PrimeTwists.Aux

open ComplexAdic Cardinal
open scoped Cardinal

/-- Both fields have transcendence degree continuum over any chosen
countable common base field. A bijection of transcendence bases yields an
algebra isomorphism on the generated polynomial algebras. Extending to their
algebraic closures preserves the two maps from the base field. -/
theorem equiv_over_countable (R : Type) [Field R] [Algebra R ℂ] [Algebra R B]
    (hR : #R ≤ ℵ₀) : ∃ e : ℂ ≃+* B, ∀ z : R, e (algebraMap R ℂ z) = algebraMap R B z := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R B
  have hs' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hR
    (by rw [mk_complex]; exact aleph0_lt_continuum)
  have ht' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hR
    (by rw [ComplexAdic.cardinal]; exact aleph0_lt_continuum)
  obtain ⟨u⟩ := Cardinal.eq.mp <| hs'.symm.trans <|
    mk_complex.trans <| ComplexAdic.cardinal.symm.trans ht'
  let E := (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv R u)).trans ht.1.aevalEquiv
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv ℂ B E.toRingEquiv, fun z => ?_⟩
  rw [IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range (Subtype.val : s → ℂ))) ℂ,
    IsAlgClosure.equivOfEquiv_algebraMap, AlgEquiv.coe_toRingEquiv, E.commutes,
    ← IsScalarTower.algebraMap_apply]

/-- An arbitrary embedding and a suitable isomorphism agree on every
algebraic number. We do not assert their agreement on transcendental inputs. -/
theorem equiv_extending_algebraic (ι : ℂ →+* B) :
    ∃ e : ℂ ≃+* B, ∀ z : ℂ, IsAlgebraic ℚ z → e z = ι z := by
  let R := algebraicClosure ℚ ℂ
  let : Algebra R B := (ι.comp (algebraMap R ℂ)).toAlgebra
  have hR : #(↥R) ≤ ℵ₀ := by
    simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ R
  obtain ⟨e, he⟩ := equiv_over_countable R hR
  refine ⟨e, fun z hz => ?_⟩
  exact he ⟨z, mem_algebraicClosure_iff.mpr hz⟩

/-- In particular, the isomorphism gives the prescribed images of all
algebraic integers, including all roots of unity. -/
theorem equiv_extending (ι : ℂ →+* B) :
    ∃ e : ℂ ≃+* B, ∀ z : ℂ, IsIntegral ℤ z → e z = ι z := by
  obtain ⟨e, he⟩ := equiv_extending_algebraic ι
  exact ⟨e, fun z hz => he z (IsIntegral.isAlgebraic (IsIntegral.tower_top hz))⟩

end PrimeTwists.Aux
