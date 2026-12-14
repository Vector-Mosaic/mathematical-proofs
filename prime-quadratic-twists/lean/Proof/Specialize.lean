-- The statement of GammaOneRepresentation below is adapted from the
-- Anthropic FLT formalization, Copyright 2026 Anthropic, PBC (Apache-2.0).
-- See Representation/NOTICE and Representation/LICENSE for attribution.
import Extending
import Coeff
import GammaEigen
import AdicRealization
import ValuationFrobenius

/-!
# The two-adic specialization of the weight-two representation theorem

The statement below uses the exact coefficient data and quantifiers from
Anthropic’s Γ₁ theorem. We retain its residue-field definition of Frobenius.
The specialization does not use the extra assertion about inertia.
-/

noncomputable section
namespace PrimeTwists.Aux

open ComplexAdic UpperHalfPlane HeckeRing.GL2 Polynomial
open scoped NumberField MatrixGroups

/-- The published input, with the original definition files. -/
def GammaOneRepresentation : Prop :=
  ∀ {M : ℕ} [NeZero M] {ε : DirichletCharacter ℂ M} {h : CuspForm (CongruenceSubgroup.Gamma1 M) 2}
    (_hh : CuspForm.IsEigenformWith ε h)
    (lam : ℕ) [Fact lam.Prime] (S : Finset ℕ) (_hlamS : lam ∈ S)
    (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (IsLocalRing.maximalIdeal O') O'] [Finite (IsLocalRing.ResidueField O')]
    [CharZero O'] (_hlamO' : (lam : O') ∈ IsLocalRing.maximalIdeal O')
    (R : Type) [CommRing R] (toC : R →+* ℂ) (_htoC : Function.Injective toC) (φ : R →+* O')
    (b e : ℕ → R)
    (_hb : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → ℓ ∉ S → toC (b ℓ) = ModularFormClass.qCoeff h ℓ)
    (_he : ∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → ℓ ∉ S → toC (e ℓ) = ε (ℓ : ZMod M)),
    ∃ (O'' : Type) (_ : CommRing O'') (_ : IsDomain O'') (_ : IsDiscreteValuationRing O'')
        (_ : IsAdicComplete (IsLocalRing.maximalIdeal O'') O'')
        (_ : Finite (IsLocalRing.ResidueField O'')) (_ : CharZero O'')
        (_ : Algebra O' O'') (_ : Module.Finite O' O'') (_ : IsLocalHom (algebraMap O' O'')),
      Function.Injective (algebraMap O' O'') ∧
      ∃ ρ : GaloisRepAdic O'',
        (∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ M → ℓ ∉ S →
          ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime ℓ →
            ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, A.IsFrobeniusAt σ ℓ →
              LinearMap.charpoly (ρ.ρ σ) =
                X ^ 2 - C (algebraMap O' O'' (φ (b ℓ))) * X
                  + C (algebraMap O' O'' (φ (e ℓ) * (ℓ : O')))) ∧
        (∀ ℓ : ℕ, ℓ.Prime → ¬ ℓ ∣ M → ℓ ≠ lam → ρ.IsUnramifiedAt ℓ)

theorem deligne_of_gamma_one (h : GammaOneRepresentation) (u : ℂ ≃+* B) :
    Deligne u.toRingHom := by
  intro M _ g
  obtain ⟨D,b,e,hD⟩ := lift_coefficients u.toRingHom M g
  let α : D.A →+* ℂ := u.symm.toRingHom.comp D.i
  have ha : Function.Injective α := u.symm.injective.comp D.injective
  have eq {a : D.A} {x : ℂ} (h : D.i a = u.toRingHom x) : α a = x :=
    (congrArg u.symm h).trans (u.symm_apply_apply x)
  obtain ⟨T,_,_,_,_,_,_,_,_,_,hT,ρ,hρ,_⟩ :=
    h (gamma_eigen M g) 2 {2} (by simp) D.A (by simpa only [Nat.cast_ofNat] using D.two)
      D.A α ha (RingHom.id _) b e
      (fun p hp hm _ => eq (hD p hp hm).1) (fun p hp hm _ => eq (hD p hp hm).2)
  obtain ⟨j,hj,hj'⟩ := lift_map hT D.i D.injective D.bounded
  obtain ⟨f,hf,hchar⟩ := adic_realization T j hj ρ
  refine ⟨f,hf,fun p hp hgood σ hσ => ?_⟩
  have hm : ¬ p ∣ M := fun h => hgood (dvd_mul_of_dvd_right h _)
  have hn : p ∉ ({2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    rintro rfl
    exact hgood (dvd_mul_right _ _)
  obtain ⟨A,hA,hfrob⟩ := valuation_frobenius p hp σ hσ
  rw [hchar, hρ p hp hm hn A hA σ hfrob]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C, hj', RingHom.id_apply, map_mul, map_natCast, (hD p hp hm).1,
    (hD p hp hm).2, mul_comm (p : B)]
  simp

/-- A field embedding need not be surjective. Only its restrictions to
algebraic integers are used in the two Frobenius coefficients. -/
theorem deligne_at (h : GammaOneRepresentation) (ι : ℂ →+* B) : Deligne ι := by
  obtain ⟨u, hu⟩ := equiv_extending ι
  intro M _ g
  obtain ⟨ρ,hρ,hp⟩ := deligne_of_gamma_one h u M g
  refine ⟨ρ,hρ,fun p hprime hgood σ hσ => ?_⟩
  have hm : ¬ p ∣ M := fun h => hgood (dvd_mul_of_dvd_right h _)
  have he : IsIntegral ℤ ((MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) p) := by
    let w := ZMod.unitOfCoprime p (hprime.coprime_iff_not_dvd.mpr hm)
    change IsIntegral ℤ ((MulChar.ofUnitHom g.χ) (w : ZMod M))
    rw [MulChar.ofUnitHom_coe]
    exact g.χ.isIntegral_coe_apply w
  rw [hp p hprime hgood σ hσ]
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    hu _ he, hu _ (g.isIntegral_qExpansion_coeff (by decide) p)]

end PrimeTwists.Aux
#print axioms PrimeTwists.Aux.deligne_of_gamma_one

#print axioms PrimeTwists.Aux.deligne_at
