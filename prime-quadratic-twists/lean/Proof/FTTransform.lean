import FTBase
import HTauOrder

/-!
# Changing the marking under the modular group

The homothety from the lattice at γτ back to the lattice at τ has
factor cτ+d, for (c,d) the bottom row of γ. The marking 1/n therefore
becomes (cτ+d)/n. For γ in Γ₀(n) this is another generator of the same
cyclic subgroup, so the parametrization takes the same value.
-/

noncomputable section
namespace PrimeTwists.ModularMap

open Elliptic Elliptic.Specialize Hecke UpperHalfPlane TauCeti Isogeny CongruenceSubgroup
open scoped Classical WeierstrassCurve UpperHalfPlane MatrixGroups

variable {B : ShortCurve} {n : ℕ}

private theorem change_lattice (γ : SL(2, ℤ)) (τ : ℍ) :
    ∃ e : Isogeny (γ • τ).periodPair.ellipticLatticeModel.toAffine
        τ.periodPair.ellipticLatticeModel.toAffine, e.degree = 1 ∧
      ∀ z : ℂ, (Hom.ofIsogeny e).pointMap ((γ • τ).periodPair.weierstrassPoint z) =
        τ.periodPair.weierstrassPoint (((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) * z) := by
  let u := Units.mk0 _ (denom_ne_zero γ τ)
  have hu : (u • (γ • τ).periodPair).lattice = τ.periodPair.lattice := by
    rw [PeriodPair.lattice_smul_eq_of_lattice_eq u (lattice_periodPair_smul γ τ)]
    exact congrArg PeriodPair.lattice (smul_inv_smul u τ.periodPair)
  obtain ⟨e, hd, he, _⟩ := period_hom (γ • τ).periodPair τ.periodPair u (by
    intro z hz
    rw [← hu]
    exact (mem_scaled _ _ _).mpr ⟨z, hz, rfl⟩)
  refine ⟨e, by rw [hd, hu, AddSubgroup.relIndex_self], ?_⟩
  simpa only [u, Units.val_mk0, ModularGroup.denom_apply] using he

/-- The transformed marking still has exact order n, including n = 1. -/
theorem atTau_sl_order (hn : n ≠ 0) (γ : SL(2, ℤ)) (τ : ℍ) :
    addOrderOf (τ.periodPair.weierstrassPoint
      (((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) / (n : ℂ))) = n := by
  obtain ⟨e, hd, he⟩ := change_lattice γ τ
  have h := preserved_order e (by rw [hd]; exact Nat.coprime_one_left n)
    _ (atTau_order (γ • τ) hn)
  rwa [he, ← mul_div_assoc, mul_one] at h

/-- The value at γτ in terms of the coefficients and a marking at τ. -/
theorem atTau_sl (P : Parameter B n) (hn : n ≠ 0) (γ : SL(2, ℤ)) (τ : ℍ) :
    atTau P (γ • τ) = P.value τ.periodPair.ellipticLatticeModel
      (τ.periodPair.weierstrassPoint (((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) / (n : ℂ))) := by
  obtain ⟨e, hd, he⟩ := change_lattice γ τ
  have h := (P.iso _ _ e hd _ (atTau_order (γ • τ) hn)).symm
  rw [he, ← mul_div_assoc, mul_one] at h
  exact h

/-- A Γ₀(n) change of lattice basis acts by the unit in the bottom right entry. -/
theorem gamma0_generator (hn : n ≠ 0) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 n) (τ : ℍ) :
    ∃ k : ℕ, k.Coprime n ∧ (k : ZMod n) = (γ 1 1 : ℤ) ∧
      τ.periodPair.weierstrassPoint (((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) / (n : ℂ)) =
        k • τ.periodPair.weierstrassPoint (1 / (n : ℂ)) := by
  let : NeZero n := ⟨hn⟩
  have hc := Gamma0_mem.mp hγ
  let k := ((γ 1 1 : ℤ) : ZMod n).val
  have hk : (k : ZMod n) = (γ 1 1 : ℤ) := ZMod.natCast_zmod_val _
  refine ⟨k, ?_, hk, ?_⟩
  · have hdet := Matrix.SpecialLinearGroup.intCast_fin_two_mul_sub_mul_eq_one
      (R := ZMod n) γ
    rw [hc, mul_zero, sub_zero, ← hk] at hdet
    exact (ZMod.isUnit_iff_coprime k n).mp
      ⟨⟨k, (γ 0 0 : ℤ), (mul_comm _ _).trans hdet, hdet⟩, rfl⟩
  · have hm : (Int.cast : ℤ → ZMod n) ∘ ![γ 1 0, γ 1 1 - (k : ℤ)] = 0 := by
      ext i
      fin_cases i <;> simp [hc, hk]
    rw [PeriodPair.nsmul_weierstrassPoint, ← mul_div_assoc, mul_one,
      PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff]
    convert div_mem_lattice_periodPair_of_intCast_comp_eq_zero τ hm using 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    ring

/-- Invariance of the complex point-valued parameter under Γ₀(n). -/
theorem atTau_gamma0 (P : Parameter B n) (hn : n ≠ 0) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 n) (τ : ℍ) : atTau P (γ • τ) = atTau P τ := by
  obtain ⟨k, hk, _, hgen⟩ := gamma0_generator hn γ hγ τ
  rw [atTau_sl P hn, hgen]
  exact P.generator _ _ (atTau_order τ hn) k hk

#print axioms atTau_sl_order
#print axioms atTau_sl
#print axioms atTau_gamma0

end PrimeTwists.ModularMap
