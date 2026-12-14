import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Differential

/-!
# The differential of the normalized Vélu quotient

Every translation preserves the invariant differential. Differentiating
the sum defining Vélu's X gives two expressions for dX, and the triple
pole of Vélu's Y determines the scalar.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize

open TauCeti Isogeny WeierstrassCurve.Affine
open scoped WeierstrassCurve

variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve K} [W.IsElliptic]

attribute [local instance] Fintype.ofFinite

omit [DecidableEq K] in
private theorem D_genericX (V : WeierstrassCurve K) [V.IsElliptic] :
    KaehlerDifferential.D K V.toAffine.FunctionField (genericX V.toAffine) =
      invariantDifferentialDenom V.toAffine • invariantDifferential V.toAffine := by
  rw [invariantDifferential_def, smul_smul,
    mul_inv_cancel₀ (invariantDifferentialDenom_ne_zero _), one_smul]

private theorem D_translate (P : (W⁄K).toAffine.Point) :
    KaehlerDifferential.D K W.toAffine.FunctionField
        (translation W.toAffine P (genericX W.toAffine)) =
      translation W.toAffine P (invariantDifferentialDenom W.toAffine) •
        invariantDifferential W.toAffine := by
  have h := congrArg
    (KaehlerDifferential.mapSemilinear (translation W.toAffine P).toAlgHom)
    (D_genericX W)
  rw [KaehlerDifferential.mapSemilinear_D, KaehlerDifferential.mapSemilinear_smul,
    mapSemilinear_translation_invariantDifferential] at h
  exact h

private theorem D_veluX (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ] :
    KaehlerDifferential.D K W.toAffine.FunctionField (veluX W.toAffine Φ) =
      (∑ P : Φ, translation W.toAffine P (invariantDifferentialDenom W.toAffine)) •
        invariantDifferential W.toAffine := by
  rw [veluX_def, map_sub, Derivation.map_algebraMap, sub_zero, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun P _ => D_translate (W := W) P

private theorem sum_denom (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ] :
    ∃ b : K, (∑ P : Φ, translation W.toAffine P (invariantDifferentialDenom W.toAffine)) =
      2 * veluY W.toAffine Φ + algebraMap K W.toAffine.FunctionField W.a₁ * veluX W.toAffine Φ +
        algebraMap K W.toAffine.FunctionField b := by
  refine ⟨2 * (∑ P : Φ, Point.yCoord (P : (W⁄K).toAffine.Point)) +
    W.a₁ * (∑ P : Φ, Point.xCoord (P : (W⁄K).toAffine.Point)) + (∑ _ : Φ, W.a₃), ?_⟩
  simp only [veluX_def, veluY_def, invariantDifferentialDenom_def, map_add, map_mul, map_ofNat,
    map_sum, AlgEquiv.commutes, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- In the Vélu function field the constant function, X and Y have
distinct orders at infinity. Thus equality determines the Y coefficient. -/
private theorem compare_y (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ]
    {a b d e c : K}
    (h : 2 * veluY W.toAffine Φ +
        algebraMap K W.toAffine.FunctionField a * veluX W.toAffine Φ +
        algebraMap K W.toAffine.FunctionField b =
      (2 * veluY W.toAffine Φ +
        algebraMap K W.toAffine.FunctionField d * veluX W.toAffine Φ +
        algebraMap K W.toAffine.FunctionField e) * algebraMap K W.toAffine.FunctionField c) :
    2 = c * 2 := by
  let v : Fin 3 → W.toAffine.FunctionField :=
    ![1, veluX W.toAffine Φ, veluY W.toAffine Φ]
  let P := Place.infinity W.toAffine
  have ho : (fun i => P.ord (v i)) = ![0, -2, -3] := by
    funext i
    fin_cases i <;> simp [v, P]
  have hv : LinearIndependent K v :=
    P.linearIndependent_of_injective_ord
      (fun i => by fin_cases i <;> simp [v]) (by rw [ho]; decide)
  let r : Fin 3 → K := ![b - c * e, a - c * d, 2 - c * 2]
  have hr : ∑ i, r i • v i = 0 := by
    simp only [Fin.sum_univ_three, r, v, Matrix.cons_val, Algebra.smul_def, map_sub, map_mul,
      map_ofNat]
    linear_combination h
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv r hr 2)

/-- The Vélu normalization fixes the scalar itself in characteristic
different from two. No condition on the order of the kernel is needed. -/
theorem velu_scalar_eq_one (h2 : (2 : K) ≠ 0)
    (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ] {c : K}
    (he : (veluIsogeny W.toAffine Φ).pullbackDifferential
      (invariantDifferential (veluCurve W.toAffine Φ).toAffine) =
        c • invariantDifferential W.toAffine) : c = 1 := by
  obtain ⟨b, hb⟩ := sum_denom (W := W) Φ
  have h := congrArg (veluIsogeny W.toAffine Φ).pullbackDifferential
    (D_genericX (veluCurve W.toAffine Φ))
  rw [pullbackDifferential_D, fieldPullback_veluIsogeny_genericX, D_veluX, hb,
    pullbackDifferential_smul, he, ← IsScalarTower.algebraMap_smul W.toAffine.FunctionField c,
    smul_smul] at h
  have hrel := smul_left_injective W.toAffine.FunctionField
    (invariantDifferential_ne_zero W.toAffine) h
  simp only [invariantDifferentialDenom_def, map_add, map_mul, map_ofNat, AlgHom.commutes,
    fieldPullback_veluIsogeny_genericX, fieldPullback_veluIsogeny_genericY] at hrel
  apply mul_right_cancel₀ h2
  rw [one_mul]
  exact (compare_y (W := W) Φ hrel).symm

/-- The normalized Vélu quotient pulls back the invariant differential
of its target to the invariant differential of its source. -/
theorem velu_pullback (h2 : (2 : K) ≠ 0)
    (Φ : AddSubgroup (W⁄K).toAffine.Point) [Finite Φ] :
    (veluIsogeny W.toAffine Φ).pullbackDifferential
      (invariantDifferential (veluCurve W.toAffine Φ).toAffine) =
        invariantDifferential W.toAffine := by
  obtain ⟨c, he⟩ :=
    (veluIsogeny W.toAffine Φ).existsUnique_pullbackDifferential_invariantDifferential_eq_smul.exists
  rw [he, velu_scalar_eq_one (W := W) h2 Φ he, one_smul]

#print axioms velu_scalar_eq_one
#print axioms velu_pullback

end PrimeTwists.Elliptic.Specialize
