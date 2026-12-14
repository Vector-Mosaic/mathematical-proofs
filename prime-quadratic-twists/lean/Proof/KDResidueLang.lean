import Mathlib
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Node
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Iteration
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import TauCeti.FieldTheory.Finite.FrobeniusFixed

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve Classical
open TauCeti.Isogeny Polynomial

namespace PrimeTwists.Descent

variable {k K : Type*} [Field k] [Fintype k] [Field K] [Algebra k K]
  [DecidableEq K] [IsAlgClosed K]

omit [DecidableEq K] in
/-- Nonzero integral powers are surjective on the geometric multiplicative group. -/
private theorem div_units {z : ℤ} (hz : z ≠ 0) (x : Additive Kˣ) :
    ∃ y : Additive Kˣ, z • y = x := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : K)
    (show 0 < z.natAbs by omega)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : z.natAbs ≠ 0)] at hb
    exact x.toMul.ne_zero hb.symm
  let y := Additive.ofMul (Units.mk0 b hb0)
  have hy : (z.natAbs : ℤ) • y = x := by
    apply Additive.toMul.injective
    rw [toMul_zsmul, zpow_natCast]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hb
  rcases le_total 0 z with h | h
  · exact ⟨y, by rwa [show (z.natAbs : ℤ) = z by omega] at hy⟩
  · exact ⟨-y, by rw [zsmul_neg, ← neg_zsmul, show -z = (z.natAbs : ℤ) by omega, hy]⟩

private theorem lang_cusp {W : WeierstrassCurve k} {x₀ y₀ : k} {α : K}
    (h : (W⁄K).toAffine.IsSingular (algebraMap k K x₀) (algebraMap k K y₀))
    (hα : α ^ 2 + (W⁄K).a₁ * α - (3 * algebraMap k K x₀ + (W⁄K).a₂) = 0)
    (hc : 2 * α + (W⁄K).a₁ = 0) (P : (W⁄K).toAffine.Point) :
    ∃ Q : (W⁄K).toAffine.Point, Point.map (FiniteField.frobeniusAlgHom k K) Q - Q = P := by
  let fr := FiniteField.frobeniusAlgHom k K
  let e := Point.cuspAddEquiv h hα hc
  -- The repeated tangent is fixed even in characteristic two.
  have hfr : fr α = α := by
    have ht := congrArg fr hα
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, WeierstrassCurve.baseChange,
      map_a₁, map_a₂, AlgHom.commutes, map_zero] at ht
    simp only [WeierstrassCurve.baseChange, map_a₁, map_a₂] at hα hc
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination ht - hα - (fr α - α) * hc
  have he (Q : (W⁄K).toAffine.Point) : e (Point.map fr Q) = fr (e Q) := by
    cases Q with
    | zero => rw [← Point.zero_def, map_zero, map_zero, map_zero]
    | some x y hxy =>
      unfold e
      rw [Point.map_some, Point.cuspAddEquiv_some, Point.cuspAddEquiv_some, map_div₀,
        map_sub, map_sub, map_sub, map_mul, map_sub, hfr, AlgHom.commutes, AlgHom.commutes]
  have hd : 0 < (X ^ Fintype.card k - X : K[X]).degree := by
    rw [degree_X_pow_sub_X Fintype.one_lt_card]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card k)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (X ^ Fintype.card k - X - C (e P))
    (by rw [degree_sub_C hd]; exact hd.ne')
  refine ⟨e.symm t, e.injective ?_⟩
  change e (Point.map fr (e.symm t) - e.symm t) = _
  rw [map_sub, he, e.apply_symm_apply]
  simpa [fr, sub_eq_zero] using ht

private theorem lang_singular {W : WeierstrassCurve k} (hΔ : W.Δ = 0)
    (P : (W⁄K).toAffine.Point) :
    ∃ Q : (W⁄K).toAffine.Point, Point.map (FiniteField.frobeniusAlgHom k K) Q - Q = P := by
  obtain ⟨x₀, y₀, h⟩ := exists_isSingular_of_Δ_eq_zero W.toAffine hΔ
  have hsing : (W⁄K).toAffine.IsSingular (algebraMap k K x₀) (algebraMap k K y₀) := by
    simpa using h.baseChange (Algebra.ofId k K)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C (W⁄K).a₁ * X + C (-(3 * algebraMap k K x₀ + (W⁄K).a₂)))
    (by rw [degree_quadratic one_ne_zero]; decide)
  replace hα : α ^ 2 + (W⁄K).a₁ * α - (3 * algebraMap k K x₀ + (W⁄K).a₂) = 0 := by
    simpa [sub_eq_add_neg] using hα
  by_cases hn : 2 * α + (W⁄K).a₁ = 0
  · exact lang_cusp hsing hα hn P
  -- At a node, Frobenius acts as multiplication by ±q.
  have hc : W.c₄ ≠ 0 := by
    intro h0
    have h4 := Affine.c₄_eq_of_isSingular hsing hα
    have : (W⁄K).c₄ ≠ 0 := h4.symm ▸ pow_ne_zero 4 hn
    exact this (by simp [WeierstrassCurve.baseChange, h0])
  let e := Point.nodeAddEquiv hsing hα hn
  have hz : W.frobeniusTrace * Nat.card k - 1 ≠ (0 : ℤ) := by
    intro h0
    have hu := isUnit_of_mul_isUnit_right (show IsUnit (W.frobeniusTrace * (Nat.card k : ℤ))
      by rw [sub_eq_zero.mp h0]; exact isUnit_one)
    have := Int.isUnit_iff.mp hu
    have hq : 1 < Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    omega
  obtain ⟨t, ht⟩ := div_units hz (e P)
  refine ⟨e.symm t, e.injective ?_⟩
  rw [Point.map_frobeniusAlgHom_eq_zsmul hΔ hc, map_sub, map_zsmul, e.apply_symm_apply]
  rwa [sub_smul, one_zsmul] at ht

/-- Lang surjectivity on the nonsingular locus of every Weierstrass cubic over a finite field. -/
theorem residue_lang (W : WeierstrassCurve k) (P : (W⁄K).toAffine.Point) :
    ∃ Q : (W⁄K).toAffine.Point, Point.map (FiniteField.frobeniusAlgHom k K) Q - Q = P := by
  by_cases hΔ : W.Δ = 0
  · exact lang_singular hΔ P
  let : W.IsElliptic := (W.isElliptic_iff).mpr (isUnit_iff_ne_zero.mpr hΔ)
  have hn := Hom.one_sub_pow_ofIsogeny_baseChangeFrobenius_ne_zero (K := K) W 1 Nat.one_pos
  rw [pow_one] at hn
  obtain ⟨Q, hQ⟩ := Hom.pointMap_surjective hn (-P)
  rw [Hom.sub_pointMap, Hom.one_def, Hom.id_pointMap,
    Hom.pointMap_ofIsogeny_baseChangeFrobenius] at hQ
  exact ⟨Q, by rw [← neg_sub, hQ, neg_neg]⟩

#print axioms residue_lang

end PrimeTwists.Descent
