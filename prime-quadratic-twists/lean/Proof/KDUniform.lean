import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# A common multiplier for the finite places

An elliptic equation has good reduction away from a finite set. Thus the
maximum of four and the minimal discriminant valuations on that set suffices
in the factorial bound for unramified local cohomology at every finite place.
-/

open IsDedekindDomain NumberField ValuativeRel WeierstrassCurve
open scoped WeierstrassCurve

namespace PrimeTwists.Descent

/-- One nonzero integer divisible by all the unramified local multipliers. -/
theorem uniform_multiplier (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ b : ℕ, b ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (max 4 ((E⁄(v.adicCompletion ℚ)).localMinimalDiscriminantValuation
        𝒪[v.adicCompletion ℚ])).factorial ∣ b := by
  classical
  let d := fun v : HeightOneSpectrum (𝓞 ℚ) ↦
    (E⁄(v.adicCompletion ℚ)).localMinimalDiscriminantValuation 𝒪[v.adicCompletion ℚ]
  have hd : ∀ᶠ v in Filter.cofinite, d v = 0 := by
    filter_upwards [TauCeti.eventually_isElliptic_integralModel_adicCompletion (𝓞 ℚ) E] with v hv
    -- The completion and its characteristic-zero field structure give the same ℚ-algebra.
    have ha : HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v =
        (inferInstance : Algebra ℚ (v.adicCompletion ℚ)) := Subsingleton.elim _ _
    rw [ha] at hv
    obtain ⟨hI, hΔ⟩ := hv
    let := hI
    have hg : (E⁄(v.adicCompletion ℚ)).HasGoodReduction 𝒪[v.adicCompletion ℚ] :=
      (hasGoodReduction_iff_isUnit_integralModel_Δ _ _).2 hΔ.1
    exact (localMinimalDiscriminantValuation_eq_zero_iff _ _).2 (hg.hasGoodReduction_minimal _)
  let S := (Filter.eventually_cofinite.mp hd).toFinset
  refine ⟨(max 4 (S.sup d)).factorial, (Nat.factorial_pos _).ne', fun v ↦ ?_⟩
  apply Nat.factorial_dvd_factorial
  apply max_le_max le_rfl
  by_cases h : d v = 0
  · exact h.le.trans (Nat.zero_le _)
  · have hv : v ∈ S := by
      rw [Set.Finite.mem_toFinset]
      exact h
    exact Finset.le_sup (f := d) hv

#print axioms uniform_multiplier

end PrimeTwists.Descent
