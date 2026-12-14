import Mathlib
import KDInertiaGroup

open TauCeti ValuativeRel WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve Classical

namespace PrimeTwists.Descent

section Points

variable {F : Type*} [Field F] (E : WeierstrassCurve F)
  (L : IntermediateField F (SeparableClosure F)) [DecidableEq L]

/-- Include points of a finite layer in the discrete geometric coefficient module. -/
noncomputable def layerPoint : (E⁄L).toAffine.Point →+ E.PointCoeff :=
  E.pointCoeffEquiv.toAddMonoidHom.comp (Point.map (W' := E) L.val)

theorem layerPoint_injective : Function.Injective (layerPoint E L) :=
  E.pointCoeffEquiv.injective.comp (Point.map_injective L.val)

theorem layerPoint_map [IsGalois F L] (σ : AbsoluteGaloisGroup F) (P : (E⁄L).toAffine.Point) :
    layerPoint E L (Point.map (σ.restrictNormal L).toAlgHom P) = σ • layerPoint E L P := by
  simp only [layerPoint, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    smul_pointCoeffEquiv, Point.map_map]
  have h : L.val.comp (σ.restrictNormal L).toAlgHom = σ.toAlgHom.comp L.val :=
    AlgHom.ext fun x => AlgEquiv.restrictNormal_commutes σ L x
  rw [h]

/-- A point fixed by the absolute subgroup of a layer descends there coordinatewise. -/
theorem exists_layerPoint (P : E.PointCoeff)
    (hP : ∀ σ ∈ L.fixingSubgroup, σ • P = P) :
    ∃ Q : (E⁄L).toAffine.Point, layerPoint E L Q = P := by
  let X := E.pointCoeffEquiv.symm P
  have hX (σ : AbsoluteGaloisGroup F) (hσ : σ ∈ L.fixingSubgroup) :
      Point.map σ.toAlgHom X = X := by
    unfold X
    rw [← pointCoeffEquiv_symm_smul, hP σ hσ]
  have hmem (x : SeparableClosure F) (h : ∀ σ ∈ L.fixingSubgroup, σ x = x) :
      x ∈ Set.range L.val := by
    have hx := (IntermediateField.mem_fixedField_iff _ x).mpr h
    rw [InfiniteGalois.fixedField_fixingSubgroup] at hx
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := (Point.exists_map_eq_iff X L.val).mpr
    ⟨hmem X.xCoord fun σ hσ => by
       rw [← AlgEquiv.coe_toAlgHom, ← Point.xCoord_map, hX σ hσ],
     hmem X.yCoord fun σ hσ => by
       rw [← AlgEquiv.coe_toAlgHom, ← Point.yCoord_map, hX σ hσ]⟩
  exact ⟨Q, E.pointCoeffEquiv.eq_symm_apply.mp hQ⟩

/-- Descend the cocycle as a function and descend every value as a point.
The last equality identifies its inflation with the original cocycle. -/
theorem layer_point_cocycle [IsGalois F L]
    (z : AbsoluteGaloisGroup F → E.PointCoeff)
    (hc : ∀ σ τ, z (σ * τ) = z σ + σ • z τ)
    (hL : ∀ σ ∈ L.fixingSubgroup, z σ = 0) :
    ∃ c : Gal(L/F) → (E⁄L).toAffine.Point,
      (∀ σ τ, c (σ * τ) = c σ + Point.map σ.toAlgHom (c τ)) ∧
      ∀ σ : AbsoluteGaloisGroup F, layerPoint E L (c (σ.restrictNormal L)) = z σ := by
  let r : AbsoluteGaloisGroup F →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (SeparableClosure F)
  have hk : r.ker = L.fixingSubgroup := IntermediateField.restrictNormalHom_ker L
  have heq (σ τ : AbsoluteGaloisGroup F) (h : r σ = r τ) : z σ = z τ := by
    have hστ : σ⁻¹ * τ ∈ L.fixingSubgroup := by
      rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    rw [← mul_inv_cancel_left σ τ, hc, hL _ hστ, smul_zero, add_zero]
  have hfix (τ : AbsoluteGaloisGroup F) : ∀ σ ∈ L.fixingSubgroup, σ • z τ = z τ := by
    intro σ hσ
    have hσ' : r σ = 1 := MonoidHom.mem_ker.mp (hk.symm ▸ hσ)
    have h := heq (σ * τ) τ (by rw [map_mul, hσ', one_mul])
    rwa [hc, hL σ hσ, zero_add] at h
  choose s hs using hr
  have hr : Function.Surjective r := fun g => ⟨s g, hs g⟩
  choose c hc' using fun g => exists_layerPoint E L (z (s g)) (hfix (s g))
  have hcz (σ : AbsoluteGaloisGroup F) : layerPoint E L (c (r σ)) = z σ :=
    (hc' _).trans (heq _ _ (hs _))
  refine ⟨c, ?_, hcz⟩
  intro g h
  obtain ⟨σ, rfl⟩ := hr g
  obtain ⟨τ, rfl⟩ := hr h
  apply layerPoint_injective E L
  rw [← map_mul, hcz, hc, map_add, hcz]
  exact congrArg (z σ + ·) ((congrArg (σ • ·) (hcz τ).symm).trans
    (layerPoint_map E L σ (c (r τ))).symm)

end Points

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The zero set of the cocycle is open. Its normal core still contains inertia.
Taking the fixed field gives the finite Galois layer. -/
theorem inertia_layer (E : WeierstrassCurve F)
    (z : AbsoluteGaloisGroup F → E.PointCoeff) (hz : Continuous z)
    (hc : ∀ σ τ, z (σ * τ) = z σ + σ • z τ)
    (hi : ∀ σ ∈ sepInertia F, z σ = 0) :
    ∃ L : IntermediateField F (SeparableClosure F), Module.Finite F L ∧ IsGalois F L ∧
      sepInertia F ≤ L.fixingSubgroup ∧ ∀ σ ∈ L.fixingSubgroup, z σ = 0 := by
  have h1 : z 1 = 0 := by
    have h := hc 1 1
    rw [one_mul, one_smul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let C : OpenSubgroup (AbsoluteGaloisGroup F) :=
    { carrier := {σ | z σ = 0}
      one_mem' := h1
      mul_mem' := fun {σ τ} hσ hτ => by
        change z σ = 0 at hσ
        change z τ = 0 at hτ
        change z (σ * τ) = 0
        rw [hc, hσ, hτ, smul_zero, add_zero]
      inv_mem' := fun {σ} hσ => by
        change z σ = 0 at hσ
        change z σ⁻¹ = 0
        have h := hc σ⁻¹ σ
        rwa [inv_mul_cancel, h1, hσ, smul_zero, add_zero, eq_comm] at h
      isOpen' := hz.isOpen_preimage {0} (isOpen_discrete _) }
  let N := C.toSubgroup.normalCore
  have hI : (sepInertia F).Normal :=
    (inertiaSubgroup_normal F).map _ (absoluteGaloisGroupRestrictEquiv F).surjective
  have hIN : sepInertia F ≤ N := by
    have hIC : sepInertia F ≤ C.toSubgroup := fun σ hσ => hi σ hσ
    simpa only [Subgroup.normalCore_eq_self (sepInertia F)] using Subgroup.normalCore_mono hIC
  have : C.toSubgroup.FiniteIndex := C.finiteIndex_toSubgroup
  have hN : IsOpen (N : Set (AbsoluteGaloisGroup F)) := C.isOpen_normalCore
  let L := IntermediateField.fixedField N
  have he : L.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, N.isClosed_of_isOpen hN⟩
  have hfin : FiniteDimensional F L := by
    rw [← InfiniteGalois.isOpen_iff_finite, he]
    exact hN
  have hgal : IsGalois F L := by infer_instance
  refine ⟨L, hfin, hgal, he.symm ▸ hIN, ?_⟩
  rw [he]
  exact fun _ hσ => C.toSubgroup.normalCore_le hσ

#print axioms layer_point_cocycle
#print axioms inertia_layer

end PrimeTwists.Descent
