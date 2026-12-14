import KDPlaceFinite
import KDLoc
import KDInertiaGroup
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

open TauCeti ValuativeRel IsDedekindDomain NumberField
noncomputable section
namespace PrimeTwists.Descent

attribute [-instance] DivisionRing.toRatAlgebra in
section

variable {F : Type} [Field F] [Algebra ℚ F]

/-- Geometric extension of the embedding used for restriction in cohomology. -/
def loc_ι (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F) :
    Tate.K →ₐ[ℚ] AlgebraicClosure F :=
  (((separableClosure F (AlgebraicClosure F)).val.restrictScalars ℚ).comp τ).comp
    sepToAlg.symm.toAlgHom

theorem loc_ι_act (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F)
    (g : Gal(AlgebraicClosure F/F)) (x : Tate.K) :
    loc_ι τ (loc τ (absoluteGaloisGroupRestrictEquiv F g) x) = g (loc_ι τ x) := by
  change (τ (sepToAlg.symm (toGQ (absoluteGaloisGroupMap τ
    (absoluteGaloisGroupRestrictEquiv F g)) x)) : AlgebraicClosure F) =
    g (τ (sepToAlg.symm x))
  rw [sepToAlg_act, absoluteGaloisGroupMap_commutes]
  exact coe_absoluteGaloisGroupRestrictEquiv_apply F g (τ (sepToAlg.symm x))

end

section Local

variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

scoped instance algClosureValuativeRel : ValuativeRel (AlgebraicClosure F) :=
  algebraicExtensionValuativeRel F _

scoped instance algClosureValuativeExtension : ValuativeExtension F (AlgebraicClosure F) :=
  algebraicExtension_valuativeExtension F _

variable {F} [CharZero F]

theorem algebraic_inertia {g : Gal(AlgebraicClosure F/F)} (hg : g ∈ inertiaSubgroup F)
    (x : AlgebraicClosure F) (hx : valuation (AlgebraicClosure F) x ≤ 1) :
    valuation (AlgebraicClosure F) (g x - x) < 1 := by
  let L := (FiniteGaloisIntermediateField.adjoin F {x}).toIntermediateField
  let := finiteIntermediateFieldValuativeRel F (AlgebraicClosure F) L
  let := finiteIntermediateFieldTopology F (AlgebraicClosure F) L
  have := finiteIntermediateField_isNonarchimedeanLocalField F (AlgebraicClosure F) L
  have := finiteIntermediateField_valuativeExtension F (AlgebraicClosure F) L
  have : ValuativeExtension L (AlgebraicClosure F) :=
    ValuativeExtension.of_isScalarTower (K := F)
  let a : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin F {x} rfl⟩
  have ha : valuation L a ≤ 1 :=
    (ValuativeExtension.valuation_algebraMap_le_one_iff a).mp hx
  let b : 𝒪[L] := ⟨a, ha⟩
  have h := (LocalFieldsRamification.mem_lowerRamificationGroup_iff.mp
    (restrictNormal_mem_lowerRamificationGroup_zero L hg)) b
  rw [zero_add, Int.toNat_one, pow_one] at h
  have h' := (Valuation.mem_maximalIdeal_iff (v := valuation L)).mp h
  change valuation L ((↑(g.restrictNormal L • b) : L) - (b : L)) < 1 at h'
  rw [AlgEquiv.coe_smul_integerRing] at h'
  have h'' := (ValuativeExtension.valuation_algebraMap_lt_one_iff
    (B := AlgebraicClosure F) (g.restrictNormal L a - a)).mpr h'
  rw [map_sub, AlgEquiv.restrictNormal_commutes] at h''
  exact h''

attribute [-instance] DivisionRing.toRatAlgebra in
theorem loc_inertia [Algebra ℚ F] (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F)
    (g : AbsoluteGaloisGroup F) (hg : g ∈ sepInertia F) (x : Tate.K)
    (hx : valuation (AlgebraicClosure F) (loc_ι τ x) ≤ 1) :
    valuation (AlgebraicClosure F) (loc_ι τ (loc τ g x - x)) < 1 := by
  have h (σ : Gal(AlgebraicClosure F/F)) (hσ : σ ∈ inertiaSubgroup F) :
      valuation (AlgebraicClosure F)
        (loc_ι τ (loc τ (absoluteGaloisGroupRestrictEquiv F σ) x - x)) < 1 := by
    rw [map_sub, loc_ι_act]
    exact algebraic_inertia hσ _ hx
  obtain ⟨σ, hσ, rfl⟩ := hg
  exact h σ hσ

end Local

#print axioms loc_ι_act
#print axioms loc_inertia

attribute [-instance] DivisionRing.toRatAlgebra in
/-- The prime corresponding to a finite place belongs to the maximal ideal
of the local algebraic closure. -/
theorem loc_prime_lt (v : HeightOneSpectrum (𝓞 ℚ)) :
    valuation (AlgebraicClosure (v.adicCompletion ℚ))
      (Rat.HeightOneSpectrum.primesEquiv v).1 < 1 := by
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    rw [← Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)),
      map_natCast, ← Rat.HeightOneSpectrum.natGenerator_dvd_iff]
  have hv : v.valuation ℚ (p : ℚ) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ)]
    exact (v.valuation_lt_one_iff_mem _).mpr hp
  have hF : Valued.v (p : v.adicCompletion ℚ) < 1 := by
    rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ))]
    exact (v.valuedAdicCompletion_eq_valuation' (p : ℚ)).trans_lt hv
  have hV : valuation (v.adicCompletion ℚ) (p : v.adicCompletion ℚ) < 1 :=
    (ValuativeRel.isEquiv Valued.v (valuation (v.adicCompletion ℚ))).lt_one_iff_lt_one.mp hF
  rw [← map_natCast (algebraMap (v.adicCompletion ℚ) (AlgebraicClosure (v.adicCompletion ℚ))),
    ValuativeExtension.valuation_algebraMap_lt_one_iff]
  exact hV

/-- Choose the global-to-local embedding so that the valuation on the
algebraic closure restricts to the given place of the global closure. -/
theorem exists_loc_ι (v : HeightOneSpectrum (𝓞 ℚ))
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (w : Valuation Tate.K Γ)
    (hw : w (Rat.HeightOneSpectrum.primesEquiv v).1 < 1) :
    ∃ τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ),
      (∀ x, valuation (AlgebraicClosure (v.adicCompletion ℚ)) (loc_ι τ x) ≤ 1 ↔ w x ≤ 1) ∧
      (∀ x, valuation (AlgebraicClosure (v.adicCompletion ℚ)) (loc_ι τ x) < 1 ↔ w x < 1) := by
  let F := v.adicCompletion ℚ
  let p := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact p.1.Prime := ⟨p.2⟩
  let τ₀ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F := IsSepClosed.lift
  let u := (valuation (AlgebraicClosure F)).comap (loc_ι τ₀).toRingHom
  have hu : u p.1 < 1 := by
    rw [Valuation.comap_apply, map_natCast]
    exact loc_prime_lt v
  obtain ⟨σ, hσ⟩ := place_conjugacy (p := p.1) w u hw hu
  let τ := τ₀.comp (sepToAlg.symm.toAlgHom.comp (σ.toAlgHom.comp sepToAlg.toAlgHom))
  have he (x : Tate.K) : loc_ι τ x = loc_ι τ₀ (σ x) := by
    change (τ₀ (sepToAlg.symm (σ (sepToAlg (sepToAlg.symm x)))) : AlgebraicClosure F) =
      (τ₀ (sepToAlg.symm (σ x)) : AlgebraicClosure F)
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨τ, fun x => ?_, fun x => ?_⟩
  · rw [he]
    exact hσ.le_one_iff_le_one
  · rw [he]
    exact hσ.lt_one_iff_lt_one

#print axioms loc_prime_lt
#print axioms exists_loc_ι

end PrimeTwists.Descent
