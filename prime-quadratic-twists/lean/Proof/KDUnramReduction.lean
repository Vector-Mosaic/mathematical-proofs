import KDResidue
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Index.Unramified
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.Henselian

/-!
# Removing the nonsingular part of an unramified cocycle

For a minimal equation, reduction maps the points with nonsingular reduction onto
the nonsingular group of the special fibre. Frobenius equivariance gives Galois
equivariance over unramified extensions. Lang's theorem on the special fibre then
reduces the problem to the kernel of reduction, including at bad primes.
-/

open ValuativeRel WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve Classical

noncomputable section
namespace PrimeTwists.Descent

variable {F L : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
  [Module.Finite F L] [IsGalois F L] [TauCeti.IsUnramified F L] [DecidableEq L]
  (W : WeierstrassCurve F) [W.IsElliptic]

namespace Unramified

variable [IsMinimal 𝒪[F] W]

private abbrev E₀ (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L]
    [DecidableEq L] :=
  (W⁄L).toAffine.nonsingularReduction (valuation L)

private def redCast :
    ((integralModel (valuation L).valuationSubring (W⁄L)).map
      (IsLocalRing.residue (valuation L).valuationSubring)).toAffine.Point ≃+
        ((W.reduction 𝒪[F])⁄𝓀[L]).toAffine.Point :=
  AddEquiv.cast (M := fun V : WeierstrassCurve 𝓀[L] ↦ V.toAffine.Point)
    (W.reduction_baseChange 𝒪[F] 𝒪[L] TauCeti.algebraMap_comp_algebraMap_integerRing)

private def red :
    E₀ W L →+ ((W.reduction 𝒪[F])⁄𝓀[L]).toAffine.Point :=
  (redCast W).toAddMonoidHom.comp ((W⁄L).toAffine.nonsingularReductionHom (valuation L))

omit [Module.Finite F L] in
private theorem red_surjective :
    Function.Surjective (red (L := L) W) :=
  (redCast (L := L) W).surjective.comp
    (nonsingularReductionHom_surjective (W := (W⁄L).toAffine) (valuation L))

omit [Module.Finite F L] in
private theorem red_eq_zero (P : E₀ W L) :
    red W P = 0 ↔ (P : (W⁄L).toAffine.Point) = 0 ∨
      1 < valuation L (P : (W⁄L).toAffine.Point).xCoord := by
  change redCast W ((W⁄L).toAffine.nonsingularReductionHom (valuation L) P) = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff, nonsingularReductionHom_eq_zero_iff]

private theorem red_frobenius (P : E₀ W L) :
    let φ : Gal(L/F) := TauCeti.frobeniusAlgEquiv
    ∃ Q : E₀ W L, Q.val = Point.map φ.toAlgHom P.val ∧
      red W Q = Point.map (TauCeti.residueFieldAutEquiv φ).toAlgHom (red W P) := by
  intro φ
  let _ := Fintype.ofFinite 𝓀[F]
  have hφ : ∀ x, valuation L x ≤ 1 →
      valuation L (φ.toAlgHom x - x ^ Fintype.card 𝓀[F]) < 1 := by
    intro x hx
    rw [Fintype.card_eq_nat_card]
    exact TauCeti.valuation_frobeniusAlgEquiv_sub_pow (K := F) (L := L)
      ⟨x, ((valuation L).mem_valuationSubring_iff x).mpr hx⟩
  let _ : Algebra 𝓀[F] (IsLocalRing.ResidueField (valuation L).valuationSubring) :=
    inferInstanceAs (Algebra 𝓀[F] 𝓀[L])
  have hC : (integralModel (valuation L).valuationSubring (W⁄L)).map
      (IsLocalRing.residue (valuation L).valuationSubring) =
      (W.reduction 𝒪[F])⁄𝓀[L] :=
    W.reduction_baseChange 𝒪[F] 𝒪[L] TauCeti.algebraMap_comp_algebraMap_integerRing
  refine ⟨⟨_, Point.map_mem_nonsingularReduction (valuation L) hC hφ P.2⟩, rfl, ?_⟩
  have he : (TauCeti.residueFieldAutEquiv φ).toAlgHom =
      FiniteField.frobeniusAlgHom 𝓀[F] 𝓀[L] := by
    rw [TauCeti.residueFieldAutEquiv_apply, MulSemiringAction.toAlgAut_apply,
      TauCeti.residueField_toAlgEquiv_frobeniusAlgEquiv]
    rfl
  rw [he]
  exact Point.cast_nonsingularReductionHom_map_eq_map_frobeniusAlgHom (valuation L) hC hφ P

private theorem red_map (σ : Gal(L/F)) (P : E₀ W L) :
    ∃ Q : E₀ W L, Q.val = Point.map σ.toAlgHom P.val ∧
      red W Q = Point.map (TauCeti.residueFieldAutEquiv σ).toAlgHom (red W P) := by
  let φ : Gal(L/F) := TauCeti.frobeniusAlgEquiv
  have hσ : σ ∈ Subgroup.zpowers φ := by
    rw [TauCeti.zpowers_frobeniusAlgEquiv]
    exact Subgroup.mem_top _
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hσ)
  clear hn hσ
  induction n with
  | zero =>
    rw [pow_zero, map_one]
    refine ⟨P, ?_, ?_⟩
    · cases P.val <;> rfl
    · cases red W P <;> rfl
  | succ n ih =>
    obtain ⟨Q,hQ,hq⟩ := ih
    obtain ⟨R,hR,hr⟩ := red_frobenius W Q
    rw [pow_succ', map_mul]
    refine ⟨R, ?_, ?_⟩
    · rw [hR, hQ, Point.map_map]
      rfl
    · rw [hr, hq, Point.map_map]
      rfl

/-- Over the residue fields a cocycle of nonsingular points has a primitive.
Lift this primitive to obtain an error term in the kernel of reduction. -/
theorem lift (c : Gal(L/F) → (W⁄L).toAffine.Point)
    (hc : ∀ σ τ, c (σ * τ) = c σ + Point.map σ.toAlgHom (c τ))
    (hc₀ : ∀ σ, c σ ∈ (W⁄L).toAffine.nonsingularReduction (valuation L)) :
    ∃ Y : (W⁄L).toAffine.Point, ∀ σ : Gal(L/F),
      let P := c σ - (Point.map σ.toAlgHom Y - Y)
      P = 0 ∨ 1 < valuation L P.xCoord := by
  let e : Gal(L/F) ≃* Gal(𝓀[L]/𝓀[F]) := TauCeti.residueFieldAutEquiv
  let c₀ : Gal(L/F) → E₀ W L := fun σ ↦ ⟨c σ, hc₀ σ⟩
  let d := fun σ ↦ red W (c₀ (e.symm σ))
  have hd : ∀ σ τ, d (σ * τ) = d σ + Point.map σ.toAlgHom (d τ) := by
    intro σ τ
    obtain ⟨Q, hQ, hq⟩ := red_map W (e.symm σ) (c₀ (e.symm τ))
    have h : c₀ (e.symm (σ * τ)) = c₀ (e.symm σ) + Q := by
      apply Subtype.ext
      rw [AddSubgroup.coe_add, hQ, map_mul]
      exact hc _ _
    change red W Q = Point.map (e (e.symm σ)).toAlgHom (d τ) at hq
    rw [e.apply_symm_apply] at hq
    exact (congrArg (red W) h).trans ((map_add _ _ _).trans (by rw [hq]))
  obtain ⟨Z, hZ⟩ := residue_h1 (W.reduction 𝒪[F]) d hd
  obtain ⟨Y, hY⟩ := red_surjective W Z
  refine ⟨Y.val, fun σ ↦ ?_⟩
  obtain ⟨Q, hQ, hq⟩ := red_map W σ Y
  have hZσ : red W (c₀ σ) = Point.map (e σ).toAlgHom Z - Z := by
    simpa only [d, e.symm_apply_apply] using hZ (e σ)
  have hz : red W (c₀ σ - (Q - Y)) = 0 := by
    change red W Q = Point.map (e σ).toAlgHom (red W Y) at hq
    rw [map_sub, map_sub, hZσ, hq, hY, sub_self]
  have := (red_eq_zero W _).mp hz
  rw [AddSubgroup.coe_sub, AddSubgroup.coe_sub, hQ] at this
  exact this

omit [Module.Finite F L] [IsGalois F L] in
/-- A single multiplier puts every point in E₀ over every finite unramified extension. -/
theorem factorial_mem (P : (W⁄L).toAffine.Point) :
    (max 4 (W.localMinimalDiscriminantValuation 𝒪[F])).factorial • P ∈
      (W⁄L).toAffine.nonsingularReduction (valuation L) := by
  have : IsMinimal (valuation L).valuationSubring (W⁄L) :=
    inferInstanceAs (IsMinimal 𝒪[L] (W⁄L))
  have : IsDiscreteValuationRing (valuation L).valuationSubring :=
    inferInstanceAs (IsDiscreteValuationRing 𝒪[L])
  have : PerfectField (IsLocalRing.ResidueField (valuation L).valuationSubring) :=
    inferInstanceAs (PerfectField 𝓀[L])
  let H := (W⁄L).toAffine.nonsingularReduction (valuation L)
  have hi : 0 < H.index := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hi
    (index_nonsingularReduction_baseChange_le_of_isUnramified W)
  rw [hk, mul_comm, mul_smul]
  exact H.nsmul_mem (H.nsmul_index_mem P) k

#print axioms lift
#print axioms factorial_mem

end Unramified
end PrimeTwists.Descent
