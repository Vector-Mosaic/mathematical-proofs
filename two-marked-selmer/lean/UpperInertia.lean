import Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
noncomputable section
open TauCeti TauCeti.ContCohomology WeierstrassCurve IsDedekindDomain ValuativeRel NumberField
open scoped Classical WeierstrassCurve NumberField
namespace TwoMarked.UpperBound
open Selmer.Descent


/-! # Good reduction and the values of representative cocycles on inertia

The integral equation itself has good reduction outside 2Δ. Inertia acts
trivially on its 2-torsion there, so every representative of a Selmer
class vanishes on the specified inertia groups. -/

def bad (x : Label) : Set Place :=
  {v | ((2 * (model x).Δ.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal}

variable {x : Label} {v : Place}

lemma two_not_mem (hv : v ∉ bad x) : ((2 : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := by
  intro h
  apply hv
  simp only [bad, Set.mem_ofPred, Nat.cast_mul]
  exact v.asIdeal.mul_mem_right _ h

lemma discr_not_mem (hv : v ∉ bad x) : ((model x).Δ : 𝓞 ℚ) ∉ v.asIdeal := by
  intro h
  apply hv
  simp only [bad, Set.mem_ofPred, Nat.cast_mul]
  apply v.asIdeal.mul_mem_left
  rcases (model x).Δ.natAbs_eq with h₁|h₁
  · rwa [h₁,Int.cast_natCast] at h
  · rw [h₁,Int.cast_neg,Int.cast_natCast] at h
    exact neg_mem_iff.mp h

attribute [-instance] DivisionRing.toRatAlgebra in
lemma good (hv : v ∉ bad x) :
    ∃ _ : WeierstrassCurve.IsIntegral 𝒪[v.adicCompletion ℚ] ((curve x)⁄(v.adicCompletion ℚ)),
      (integralModel 𝒪[v.adicCompletion ℚ] ((curve x)⁄(v.adicCompletion ℚ))).IsElliptic := by
  let L := v.adicCompletion ℚ
  have eq : ((model x)⁄𝒪[L])⁄L = (curve x)⁄L := by
    change ((model x).map (algebraMap ℤ 𝒪[L])).map (algebraMap 𝒪[L] L) = ((model x).map (algebraMap ℤ ℚ)).map (algebraMap ℚ L)
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]
    exact congrArg (model x).map (RingHom.ext_int _ _)
  have hi : WeierstrassCurve.IsIntegral 𝒪[L] ((curve x)⁄L) := by rw [← eq]; infer_instance
  refine ⟨hi, ?_⟩
  rw [isElliptic_iff]
  apply (isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 ℚ) v (x := (curve x).Δ)
    (by rw [integralModel_Δ_eq, baseChange, map_Δ])).mpr
  have h := (v.valuation_eq_one_iff_notMem (K := ℚ)).mpr (discr_not_mem hv)
  change v.valuation ℚ ((model x).map (algebraMap ℤ ℚ)).Δ = 1
  rw [map_Δ]
  rw [map_intCast] at h
  exact h

lemma point_map_injective {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (τ : SeparableClosure K →ₐ[K] SeparableClosure L) :
    Function.Injective (W.pointCoeffBaseChange τ) := by
  simp only [pointCoeffBaseChange, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom]
  exact (W⁄L).pointCoeffEquiv.injective.comp <| (AddEquiv.cast _).injective.comp <|
    (Affine.Point.map_injective _).comp W.pointCoeffEquiv.symm.injective

attribute [-instance] DivisionRing.toRatAlgebra in
section
set_option maxHeartbeats 900000
abbrev inertia (v : Place) :=
  (inertiaSubgroup (v.adicCompletion ℚ)).map
    (absoluteGaloisGroupRestrictEquiv (v.adicCompletion ℚ)).toMonoidHom

abbrev restrictInertia (v : Place) (g : inertia v) : AbsoluteGaloisGroup ℚ :=
  absoluteGaloisGroupMap (atPlace v) g.val

theorem vanish (z : Selmer.everywhere x) (hv : v ∉ bad x) (g : inertia v) :
    (asCocycle x z).val (restrictInertia v g) = 0 := by
  obtain ⟨hi,he⟩ := good hv
  have hres : ((2 : ℕ) : 𝓀[v.adicCompletion ℚ]) ≠ 0 := by
    rw [Ne, ringChar.spec, v.ringChar_residueField_adicCompletion_dvd_iff]
    exact two_not_mem hv
  have hun := (curve x).torsionRes_mem_unramifiedTorsionCohomology_of_mem_selmerGroup
    atPlace v hres (image_mem z)
  rw [mem_unramifiedTorsionCohomology_iff,torsionRes_eq_explicitMap1,asClass,
    AddMonoidHom.comp_apply,H1pi,QuotientAddGroup.mk'_apply,explicitMap1_mk,
    explicitRes1_mk,H1pi_eq_zero_iff,mem_B1_iff] at hun
  obtain ⟨T,hT⟩ := hun
  have hg := congrArg Subtype.val (hT g)
  change (g.val • T.val - T.val) =
    (curve x).pointCoeffBaseChange (atPlace v) ((asCocycle x z).val (restrictInertia v g)).val at hg
  have hfix : g.val • T.val = T.val := by
    obtain ⟨σ,hσ,heq⟩ := g.property
    rw [← heq]
    apply smul_pointCoeff_eq_self_of_mem_inertiaSubgroup (P := 0) hres _ hσ
    rw [map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp T.property
  apply Subtype.ext
  apply point_map_injective (curve x) (atPlace v)
  rw [← hg, hfix, sub_self,ZeroMemClass.coe_zero,map_zero]

abbrev Mu := KummerCoeff ℚ 2
abbrev Char := Z1 (AbsoluteGaloisGroup ℚ) Mu
abbrev Unram (x : Label) := unramifiedOutsideKummerCohomology atPlace (bad x) 2

theorem mem_unram (f : Char)
    (h : ∀ v ∉ bad x, ∀ g : inertia v, f.val (restrictInertia v g) = 0) :
    H1pi _ _ f ∈ Unram x := by
  rw [mem_unramifiedOutsideKummerCohomology_iff]
  intro v hv
  rw [H1pi, QuotientAddGroup.mk'_apply, explicitMap1_mk, explicitRes1_mk,
    H1pi_eq_zero_iff, mem_B1_iff]
  refine ⟨0,fun g => ?_⟩
  change _ = kummerCoeffBaseChange 2 (atPlace v) (f.val (restrictInertia v g))
  rw [h v hv, map_zero, smul_zero, sub_zero]

end
end TwoMarked.UpperBound

#print axioms TwoMarked.UpperBound.vanish
