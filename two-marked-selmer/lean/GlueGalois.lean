import GlueMap

/-! # Locally constant actions on the tensor and orbit groups -/

noncomputable section
open Filter Topology
namespace TwoMarked.Orbit
variable (K : Type) [Field K]

local notation "Kbar" => AlgebraicClosure K
local notation "GalK" => AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

/-- Coordinate action on tensors over an algebraic closure. -/
def χ : (GalK) →* Equiv.Perm (Mat Kbar) where
  toFun σ := {
    toFun := σ.toAlgHom.toRingHom.mapMatrix
    invFun := σ.symm.toAlgHom.toRingHom.mapMatrix
    left_inv B := by ext i j; exact σ.symm_apply_apply (B i j)
    right_inv B := by ext i j; exact σ.apply_symm_apply (B i j) }
  map_one' := by apply Equiv.ext; intro B; rfl
  map_mul' _ _ := by apply Equiv.ext; intro B; rfl

/-- Coordinate action on transformations, independent of lift. -/
def γ : (GalK) →* MulAut (G Kbar) where
  toFun σ := {
    toFun := G.map σ.toAlgHom.toRingHom
    invFun := G.map σ.symm.toAlgHom.toRingHom
    map_mul' _ _ := map_mul _ _ _
    left_inv g := by
      rw [G.map_map, show σ.symm.toAlgHom.toRingHom.comp σ.toAlgHom.toRingHom =
        RingHom.id _ by ext x; exact σ.symm_apply_apply x, G.map_id]
    right_inv g := by
      rw [G.map_map, show σ.toAlgHom.toRingHom.comp σ.symm.toAlgHom.toRingHom =
        RingHom.id _ by ext x; exact σ.apply_symm_apply x, G.map_id] }
  map_one' := by
    apply MulEquiv.ext
    intro g
    exact G.map_id g
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro g
    exact (G.map_map τ.toAlgHom.toRingHom σ.toAlgHom.toRingHom g).symm

theorem χ_apply (σ : GalK) (B : Mat Kbar) (i j : Fin 4) :
    χ K σ B i j = σ (B i j) := rfl

theorem γ_apply (σ : GalK) (g : G Kbar) :
    γ K σ g = G.map σ.toAlgHom.toRingHom g := rfl

theorem χ_smul (σ : GalK) (g : G Kbar) (B : Mat Kbar) :
    χ K σ (g • B) = γ K σ g • χ K σ B :=
  G.map_smul σ.toAlgHom.toRingHom g B

theorem coord_locallyConstant (a : Kbar) :
    IsLocallyConstant (fun σ : GalK => σ a) := by
  let L := IntermediateField.adjoin K ({a} : Set Kbar)
  let : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  have hopen := L.fixingSubgroup_isOpen.preimage (continuous_const_mul σ⁻¹)
  have hσ : σ ∈ (fun τ => σ⁻¹ * τ) ⁻¹' (L.fixingSubgroup : Set (GalK)) := by simp
  filter_upwards [hopen.eventually_mem hσ] with τ hτ
  have h := (L.mem_fixingSubgroup_iff (σ⁻¹ * τ)).mp hτ a
    (IntermediateField.mem_adjoin_simple_self K a)
  have h' : (σ * (σ⁻¹ * τ)) a = σ a := congrArg σ h
  rwa [mul_inv_cancel_left] at h'

theorem χ_locallyConstant (B : Mat Kbar) : IsLocallyConstant (fun σ => χ K σ B) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  have ht : ∀ᶠ τ : GalK in 𝓝 σ, ∀ i j, τ (B i j) = σ (B i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (IsLocallyConstant.iff_eventually_eq _).mp (coord_locallyConstant K (B i j)) σ
  exact ht.mono fun _ he => Matrix.ext he

theorem γ_locallyConstant (g : G Kbar) : IsLocallyConstant (fun σ => γ K σ g) := by
  obtain ⟨g,rfl⟩ := project_surjective g
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  have ht : ∀ᶠ τ : GalK in 𝓝 σ, ∀ i j k, τ (g.val i j k) = σ (g.val i j k) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      (IsLocallyConstant.iff_eventually_eq _).mp (coord_locallyConstant K (g.val i j k)) σ
  filter_upwards [ht] with τ hτ
  rw [γ_apply, γ_apply, G.map_project, G.map_project]
  exact congrArg project (G'.ext (funext fun i => Matrix.ext (hτ i)))

end TwoMarked.Orbit
