import KDInertiaFinite
import KDInertiaAverage
import KDUnram

/-!
# From unramified finite layers to absolute cocycles

An inertia-zero point cocycle descends to a finite unramified extension. The
finite-level bound therefore also works over the absolute Galois group.
For a cocycle vanishing only on the intersection with a normal subgroup,
averaging first costs a multiple of the subgroup's index.
-/

open TauCeti ValuativeRel WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve Classical

namespace PrimeTwists.Descent

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The uniform annihilator property over finite unramified Galois extensions. -/
def FiniteUnramifiedBound (E : WeierstrassCurve F) (e : ℕ) : Prop :=
  ∀ (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [Module.Finite F L] [IsGalois F L] [IsUnramified F L] [DecidableEq L]
    (c : Gal(L/F) → (E⁄L).toAffine.Point),
    (∀ σ τ, c (σ * τ) = c σ + Point.map σ.toAlgHom (c τ)) →
    ∃ Q : (E⁄L).toAffine.Point, ∀ σ, e • c σ = Point.map σ.toAlgHom Q - Q

/-- The component bound for a characteristic-zero elliptic curve applies uniformly. -/
theorem finite_unramified_bound [CharZero F] (E : WeierstrassCurve F) [E.IsElliptic] :
    FiniteUnramifiedBound E (max 4 (E.localMinimalDiscriminantValuation 𝒪[F])).factorial := by
  intro L _ _ _ _ _ _ _ _ _ _ c hc
  have := charZero_of_injective_algebraMap (algebraMap F L).injective
  exact unramified_h1 E c hc

/-- Pull the coboundary on a finite unramified layer back to the absolute Galois group. -/
theorem inertia_bound (E : WeierstrassCurve F) {e : ℕ} (hb : FiniteUnramifiedBound E e)
    (z : AbsoluteGaloisGroup F → E.PointCoeff) (hz : Continuous z)
    (hc : ∀ σ τ, z (σ * τ) = z σ + σ • z τ)
    (hi : ∀ σ ∈ sepInertia F, z σ = 0) :
    ∃ P : E.PointCoeff, ∀ σ, e • z σ = σ • P - P := by
  obtain ⟨L, hfin, hgal, hI, hL⟩ := inertia_layer E z hz hc hi
  let := finiteIntermediateFieldValuativeRel F (SeparableClosure F) L
  let := finiteIntermediateFieldTopology F (SeparableClosure F) L
  have := finiteIntermediateField_isNonarchimedeanLocalField F (SeparableClosure F) L
  have := finiteIntermediateField_valuativeExtension F (SeparableClosure F) L
  have : IsUnramified F L := (map_inertiaSubgroup_le_fixingSubgroup_iff L).mp hI
  obtain ⟨c, hc', hcz⟩ := layer_point_cocycle E L z hc hL
  obtain ⟨Q, hQ⟩ := hb L c hc'
  refine ⟨layerPoint E L Q, fun σ => ?_⟩
  rw [← hcz σ, ← map_nsmul, hQ, map_sub, layerPoint_map]

/-- If the cocycle vanishes on the part of inertia fixing a prescribed normal
layer, the index multiple followed by the uniform multiplier kills its class. -/
theorem inertia_bound_of_inter (E : WeierstrassCurve F) {e : ℕ} (hb : FiniteUnramifiedBound E e)
    (H : Subgroup (AbsoluteGaloisGroup F)) [H.Normal] {k : ℕ} (hk : H.index ∣ k)
    (z : AbsoluteGaloisGroup F → E.PointCoeff) (hz : Continuous z)
    (hc : ∀ σ τ, z (σ * τ) = z σ + σ • z τ)
    (hi : ∀ σ ∈ sepInertia F ⊓ H, z σ = 0) :
    ∃ P : E.PointCoeff, ∀ σ, (e * k) • z σ = σ • P - P := by
  obtain ⟨P, y, hy, hyc, hyi, hyp⟩ := inertia_adjusted (sepInertia F) H hk z hz hc hi
  obtain ⟨Q, hQ⟩ := inertia_bound E hb y hy hyc hyi
  refine ⟨Q + e • P, fun σ => ?_⟩
  rw [mul_smul, hyp, smul_add, hQ, smul_sub, smul_add, smul_comm σ e]
  abel

#print axioms finite_unramified_bound
#print axioms inertia_bound
#print axioms inertia_bound_of_inter

end PrimeTwists.Descent
