import FTConst
import FTTau
import FTTransform
import FTCusp
import FTSlash
import FCBase

/-!
# Differentials of a rational map are cusp forms with trivial character

At each cusp the map extends across the puncture. The derivative with
respect to the upper half-plane coordinate then has a factor q.
-/

noncomputable section
namespace PrimeTwists.ModularMap
open Elliptic.Specialize Hecke Canonical Complex UpperHalfPlane TauCeti
open Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2
open scoped Classical NumberField WeierstrassCurve UpperHalfPlane MatrixGroups
open scoped ModularForm

variable {B : ShortCurve} {n : ℕ} [NeZero n]

theorem slash_zero (P : Parameter B n) (i : Fin 3) (γ : SL(2,ℤ)) (hγ : γ ∈ Gamma0 n) :
    diff i (atTau P) ∣[(2 : ℤ)] mapGL ℝ γ = diff i (atTau P) := by
  have e : (fun τ : ℍ => atTau P (mapGL ℝ γ • τ)) = atTau P := by
    funext τ
    rw [mapGL_smul, atTau_gamma0 P (NeZero.ne n) γ hγ]
  rw [diff_slash (hol_atTau P (NeZero.ne n)) _ (by simp), e]

def derived (P : Parameter B n) (i : Fin 3) : CuspForm ((Gamma1 n).map (mapGL ℝ)) 2 where
  toFun := diff i (atTau P)
  slash_action_eq' := by
    rintro _ ⟨γ,hγ,rfl⟩
    exact slash_zero P i γ (Gamma1_in_Gamma0 n hγ)
  holo' := (hol_atTau P (NeZero.ne n)).mdifferentiable_diff i
  zero_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
    intro γ _
    change IsZeroAtImInfty (diff i (atTau P) ∣[(2:ℤ)] mapGL ℝ γ)
    rw [diff_slash (hol_atTau P (NeZero.ne n)) _ (by simp)]
    simp_rw [mapGL_smul]
    exact diff_zero_at_infty (NeZero.ne n) (atTau_cusp P (NeZero.ne n) γ) i

theorem derived_diamond (P : Parameter B n) (i : Fin 3) (d : (ZMod n)ˣ) :
    diamondOpCusp 2 d (derived P i) = derived P i := by
  obtain ⟨γ,hγ⟩ := Gamma0Map_toHomUnits_surjective d
  apply DFunLike.coe_injective
  rw [coe_diamondOpCusp _ _ γ hγ]
  exact slash_zero P i γ.val γ.property

#print axioms derived
#print axioms derived_diamond
end PrimeTwists.ModularMap
