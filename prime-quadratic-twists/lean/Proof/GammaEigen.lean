import PrimeTwists.Deligne
import Definitions.Def_CuspForm_PrimitiveFormGamma1
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform
import TauCeti.NumberTheory.ModularForms.HeckeSlash.BadPrime.Eigenvector
import TauCeti.NumberTheory.ModularForms.DiamondOperators

/-!
# The Γ₁ eigenform condition

Express the diamond character and the full Hecke eigensystem of a newform
in the conventions of the weight-two representation theorem.
-/

namespace PrimeTwists.Aux

open HeckeRing.GL2 UpperHalfPlane CongruenceSubgroup TauCeti
open scoped MatrixGroups ModularForm

/-- The diamond character acts by the lower right entry in the pointwise law. -/
private theorem gamma_character (M : ℕ) [NeZero M] (g : Newform M 2) :
    CuspForm.HasNebentypus (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) g.toCuspForm := by
  intro γ hγ τ
  have he := congrFun ((mem_cuspFormCharSpace_iff_nebentypus _ _ _).mp
    g.mem_charSpace ⟨γ, hγ⟩) τ
  let u := (Gamma0Map M).toHomUnits ⟨γ, hγ⟩
  change (⇑g.toCuspForm ∣[(2 : ℤ)] γ) τ = (g.χ u : ℂ) * g.toCuspForm τ at he
  rw [ModularForm.SL_slash_apply, zpow_neg, mul_comm _ (_⁻¹)] at he
  have hd := (inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero (2 : ℤ) (denom_ne_zero γ τ))).mp he
  change g.toCuspForm (γ • τ) = (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) (u : ZMod M) *
    (denom γ τ ^ (2 : ℤ) * g.toCuspForm τ)
  rw [MulChar.ofUnitHom_coe, mul_left_comm]
  exact hd

/-- A normalized newform satisfies the Γ₁ eigenform predicate, including at
the primes dividing the level. Both conventions take the expansion at width one. -/
theorem gamma_eigen (M : ℕ) [NeZero M] (g : Newform M 2) :
    CuspForm.IsEigenformWith (MulChar.ofUnitHom g.χ : DirichletCharacter ℂ M) g.toCuspForm := by
  refine ⟨g.isNorm, ?_, ?_, gamma_character M g⟩
  · intro p hp _ n
    have h := (heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul_ofUnitHom
      hp g.mem_charSpace _).mp (g.heckeTCuspNat_eq_qExpansion_coeff_smul hp) n
    rw [eq_sub_iff_add_eq] at h
    unfold ModularFormClass.qCoeff
    rw [mul_ite, mul_zero]
    exact h
  · intro p hp hpM
    exact (heckeUCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul _ hp hpM _).mp
      (g.heckeUCuspNat_eq_qExpansion_coeff_smul hp hpM)

end PrimeTwists.Aux
