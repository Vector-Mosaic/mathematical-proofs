import Mathlib
import FieldSelmerCard
import FieldSelmerOrbit
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Finiteness
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FixingSubgroup
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AlmostEverywhere
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
noncomputable section
open scoped Classical NumberField AdicCompletionExtension
open NumberField IsDedekindDomain TauCeti TauCeti.ContCohomology WeierstrassCurve
namespace TwoMarked.FieldSelmer

/-- Over a cubic field, a nonzero point of order two that is not
rational necessarily has orbit size exactly three. Its stabilizer is
precisely the absolute Galois group of that field. -/
theorem cubic_action {V G : Type*} [AddCommGroup V] [IsAddKleinFour V] [Group G]
    [DistribMulAction G V] {T : V} (hne : T ≠ 0)
    (hfixed : (∀ g : G, g • T = T) → T = 0)
    {H : Subgroup G} (hdegree : H.index = 3) (hH : ∀ g ∈ H, g • T = T) :
    (∀ x : V, x ≠ 0 → ∃ g : G, g • T = x) ∧ ∀ g : G, g • T = T → g ∈ H := by
  have he : H = MulAction.stabilizer G T := by
    have hl : H ≤ MulAction.stabilizer G T := fun g hg => hH g hg
    by_contra h
    have hmax := Subgroup.isCoatom_of_index_prime
      (H := H) (by rw [hdegree]; decide)
    have ht := hmax.2 _ (lt_of_le_of_ne hl h)
    exact hne (hfixed fun g => MulAction.mem_stabilizer_iff.mp (by rw [ht]; trivial))
  refine ⟨?_,fun g hg => he.symm ▸ MulAction.mem_stabilizer_iff.mpr hg⟩
  let : Finite V := Nat.finite_of_card_ne_zero (by simp)
  have hle : MulAction.orbit G T ⊆ ({0} : Set V)ᶜ := by
    intro v hv
    obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hv
    exact fun h => hne ((smul_eq_zero_iff_eq g).mp h)
  have hor : MulAction.orbit G T = ({0} : Set V)ᶜ := by
    refine Set.eq_of_subset_of_ncard_le hle ?_
    rw [← MulAction.index_stabilizer, ← he,hdegree]
    have h := Set.ncard_compl_add_ncard ({0} : Set V)
    rw [Set.ncard_singleton, IsAddKleinFour.card_four] at h
    omega
  intro x hx
  exact MulAction.mem_orbit_iff.mp (by rw [hor]; exact hx)

variable (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve ℚ)
  [W.IsElliptic] (σ : K →ₐ[ℚ] SeparableClosure ℚ)

abbrev iso := (separableClosureAlgEquiv ℚ K σ).toAlgHom

abbrev torsion [DecidableEq K] (W : WeierstrassCurve K) := AddSubgroup.torsionBy W.toAffine.Point ((2 : ℕ) : ℤ)

def character (T : torsion K (W⁄K)) :
    H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff 2) →+
    H1 (AbsoluteGaloisGroup K) (KummerCoeff K 2) :=
  (explicitCoeff1 _ _ ((W⁄K).weilPairingCoeff 2 (by norm_num) T)
      continuous_of_discreteTopology).comp (W.torsionRes (iso K σ) 2)

theorem lift_fixing {g : AbsoluteGaloisGroup ℚ} (hg : g ∈ σ.fieldRange.fixingSubgroup) :
    ∃ h, absoluteGaloisGroupMap (iso K σ) h = g := by
  refine ⟨(absoluteGaloisGroupEquivFixingSubgroup ℚ K σ).symm ⟨g,hg⟩, ?_⟩
  rw [iso, absoluteGaloisGroupMap_separableClosureAlgEquiv, ContinuousMonoidHom.comp_toFun,
    ContinuousMonoidHom.coe_coe, ContinuousMonoidHom.subgroupSubtype_apply,
    ContinuousMulEquiv.apply_symm_apply]

/-- The target of the coefficient map is trivial as a Galois module,
so vanishing in cohomology already means vanishing as a cocycle. -/
private theorem character_zero {F L : Type} [Field F] [Field L] [Algebra F L]
    {E : WeierstrassCurve F} (τ : SeparableClosure F →ₐ[F] SeparableClosure L)
    (χ : (E⁄L).TorsionCoeff 2 →+[AbsoluteGaloisGroup L] KummerCoeff L 2)
    {z : Z1 (AbsoluteGaloisGroup F) (E.TorsionCoeff 2)}
    (hz : explicitCoeff1 _ _ χ continuous_of_discreteTopology
      (E.torsionRes τ 2 (z : H1 _ _)) = 0)
    (h : AbsoluteGaloisGroup L) :
    χ (E.torsionCoeffBaseChange τ 2 (z.val (absoluteGaloisGroupMap τ h))) = 0 := by
  rw [torsionRes_eq_explicitMap1, explicitMap1_mk, explicitCoeff1_mk,
    H1pi_eq_zero_iff, B1_eq_bot_of_smul_eq_self (mu2_smul_eq_self L),
    AddSubgroup.mem_bot] at hz
  have e := (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ h).symm.trans (congrFun hz h)
  rwa [cocyclesMap1_apply] at e

set_option maxHeartbeats 350000 in
theorem character_injective (hd : Module.finrank ℚ K = 3)
    (hQ : ∀ T : torsion ℚ W, T = 0)
    {T : torsion K (W⁄K)} (hne : T ≠ 0) :
    Function.Injective (character K W σ T) := by
  have : IsAddKleinFour (W.TorsionCoeff 2) :=
    W.isAddKleinFour_torsionCoeff_two (by norm_num)
  have hbij := W.torsionCoeffBaseChange_bijective 2
    (τ := iso K σ) (separableClosureAlgEquiv ℚ K σ).bijective
  obtain ⟨P,hP⟩ := hbij.2 ((W⁄K).baseTorsionCoeff 2 T)
  have hTT : (W⁄K).baseTorsionCoeff 2 T ≠ 0 := fun h =>
    hne ((W⁄K).baseTorsionCoeff_injective 2 (h.trans (map_zero _).symm))
  have hne' : P ≠ 0 := fun h => hTT (by rw [← hP,h,map_zero])
  have hfix : (∀ g : AbsoluteGaloisGroup ℚ, g • P = P) → P = 0 := by
    intro H
    obtain ⟨Q,hQ'⟩ := W.exists_baseTorsionCoeff_eq_of_forall_smul_eq H
    rw [← hQ',hQ Q,map_zero]
  have hd' : σ.fieldRange.fixingSubgroup.index = 3 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
      ← σ.equivFieldRange.toLinearEquiv.finrank_eq, hd]
  have hst (g : AbsoluteGaloisGroup ℚ) (hg : g ∈ σ.fieldRange.fixingSubgroup) :
      g • P = P := by
    obtain ⟨b, rfl⟩ := lift_fixing K σ hg
    apply hbij.1
    rw [torsionCoeffBaseChange_smul, hP, smul_baseTorsionCoeff]
  obtain ⟨hor,hstab⟩ := cubic_action hne' hfix hd' hst
  refine (injective_iff_map_eq_zero _).2 ?_
  intro c
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    intro h
    rw [character, AddMonoidHom.comp_apply] at h
    rw [H1pi_eq_zero_iff,mem_B1_iff]
    refine detects P hor z.val (fun g k =>
      ((mem_Z1_iff.mp z.property).2 g k).trans (add_comm _ _)) ?_
    intro g hg
    obtain ⟨b, hb⟩ := lift_fixing K σ (hstab g hg)
    have e := character_zero (iso K σ) _ h b
    rw [hb, weilPairingCoeff_apply] at e
    by_cases hv : z.val g = 0
    · exact Or.inl hv
    right
    by_contra hp
    have hv' : W.torsionCoeffBaseChange (iso K σ) 2 (z.val g) ≠ 0 :=
      fun h => hv (hbij.1 (h.trans (map_zero _).symm))
    have hdif : W.torsionCoeffBaseChange (iso K σ) 2 (z.val g) ≠
        (W⁄K).baseTorsionCoeff 2 T := fun h => hp (hbij.1 (h.trans hP.symm))
    rw [torsionCoeffWeilPairing_two_eq_mu2NegOne _ hv' hTT hdif] at e
    exact mu2NegOne_ne_zero e

end TwoMarked.FieldSelmer

#print axioms TwoMarked.FieldSelmer.character_injective
