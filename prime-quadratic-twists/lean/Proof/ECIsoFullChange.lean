import ECVeluRed
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange

/-!
# Descent of degree-one maps over algebraically closed fields

The scaling parameter satisfies an equation of degree twelve by the
discriminant identity. The b₂, a₁ and a₃ equations determine the other
parameters. For the resulting isogeny, its invariant differential
determines it uniquely in characteristic zero.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {K L : Type} [Field K] [Field L] (f : K →+* L)
    {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

omit [W.IsElliptic] in
private theorem descend_scale [IsAlgClosed K] (C : VariableChange L)
    (h : C • W.map f = V.map f) : ∃ u : K, f u = C.u := by
  have hΔ : (C.u : L)^12 * f V.Δ = f W.Δ := by
    rw [← map_Δ, ← map_Δ, ← h, variableChange_Δ, ← mul_assoc, ← mul_pow,
      show (C.u : L) * ↑C.u⁻¹ = 1 from C.u.val_inv, one_pow, one_mul]
  have hu : (C.u : L)^12 = f (W.Δ / V.Δ) := by
    rw [map_div₀, eq_div_iff ((map_ne_zero_iff f f.injective).mpr V.isUnit_Δ.ne_zero)]
    exact hΔ
  let P := Polynomial.X^12 - Polynomial.C (W.Δ / V.Δ)
  have hm : P.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  apply (IsAlgClosed.splits P).mem_range_of_isRoot hm.ne_zero (i := f) (x := (C.u : L))
  simp [P, Polynomial.IsRoot, hu]

omit [W.IsElliptic] in
theorem descend_change [IsAlgClosed K] [CharZero L] (C : VariableChange L)
    (h : C • W.map f = V.map f) :
    ∃ D : VariableChange K, D • W = V ∧ f (D.u : K) = (C.u : L) := by
  obtain ⟨u,hu⟩ := descend_scale f C h
  have hu0 : u ≠ 0 := by
    intro hz
    exact C.u.ne_zero (by rw [← hu, hz, map_zero])
  let r := (u^2 * V.b₂ - W.b₂) / 12
  let s := (u * V.a₁ - W.a₁) / 2
  let t := (u^3 * V.a₃ - W.a₃ - r * W.a₁) / 2
  have hr : f r = C.r := by
    unfold r
    rw [map_div₀, map_sub, map_mul, map_pow, hu, ← map_b₂, ← map_b₂, ← h, variableChange_b₂,
      ← mul_assoc, ← mul_pow, show (C.u : L) * ↑C.u⁻¹ = 1 from C.u.val_inv, map_ofNat]
    ring
  have hs : f s = C.s := by
    unfold s
    rw [map_div₀, map_sub, map_mul, hu, ← map_a₁, ← map_a₁, ← h, variableChange_a₁,
      ← mul_assoc, show (C.u : L) * ↑C.u⁻¹ = 1 from C.u.val_inv, map_ofNat]
    ring
  have ht : f t = C.t := by
    unfold t
    rw [map_div₀, map_sub, map_sub, map_mul, map_mul, map_pow, hu, hr, ← map_a₃, ← map_a₃,
      ← map_a₁, ← h, variableChange_a₃, ← mul_assoc, ← mul_pow,
      show (C.u : L) * ↑C.u⁻¹ = 1 from C.u.val_inv, map_ofNat]
    ring
  let D : VariableChange K := ⟨Units.mk0 u hu0, r, s, t⟩
  have hD : D.map f = C := by
    apply VariableChange.ext
    · exact Units.ext hu
    · exact hr
    · exact hs
    · exact ht
  refine ⟨D, WeierstrassCurve.map_injective f.injective ?_, hu⟩
  change (D • W).map f = V.map f
  rw [← map_variableChange, hD, h]

theorem differential_injective [CharZero K] {φ ψ : Isogeny W.toAffine V.toAffine}
    (h : φ.pullbackDifferential (invariantDifferential V.toAffine) =
      ψ.pullbackDifferential (invariantDifferential V.toAffine)) : φ = ψ := by
  apply Hom.ofIsogeny_injective
  apply sub_eq_zero.mp
  rcases (Hom.ofIsogeny φ - Hom.ofIsogeny ψ).eq_zero_or_exists_ofIsogeny with e | ⟨χ,hχ⟩
  · exact e
  exfalso
  apply (isSeparable_iff_pullbackDifferential_ne_zero χ).mp (sep_zero χ)
  rw [← Hom.pullbackDifferential_ofIsogeny, ← hχ, Hom.pullbackDifferential_sub_invariantDifferential,
    Hom.pullbackDifferential_ofIsogeny, Hom.pullbackDifferential_ofIsogeny, h, sub_self]

theorem change_full [IsAlgClosed K] [CharZero L] (C : VariableChange L)
    (h : C • W.map f = V.map f) :
    ∃ ψ : Isogeny W.toAffine V.toAffine, ψ.map f = variableChangeIsogeny C h := by
  obtain ⟨D,hD,hu⟩ := descend_change f C h
  refine ⟨variableChangeIsogeny D hD, differential_injective ?_⟩
  rw [pullbackDifferential_variableChangeIsogeny_invariantDifferential, ← hu]
  exact map_pullbackDifferential_invariantDifferential_eq_smul _ f
    (pullbackDifferential_variableChangeIsogeny_invariantDifferential D hD)

#print axioms change_full
end PrimeTwists.Elliptic.Specialize
