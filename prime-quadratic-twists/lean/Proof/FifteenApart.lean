import TwoTower
import FifteenNoLoop
import ECTwoFormula

/-!
# Separating two normalized parameters at discriminant −15

After translation and completing the square, rescaling by a square root
of r puts the marked curve in the model y² = x³ + (a/r)x² + x.
Equal parameters would identify the source and target of a degree-two
isogeny, producing a degree-two self-isogeny.
-/

namespace PrimeTwists.Congruent
open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny WeierstrassCurve
open scoped Classical NumberField WeierstrassCurve

private theorem rescale_marked {W : WeierstrassCurve ℂ} (P : W.toAffine.Point)
    (hP : P ≠ 0) (hn : -P = P) (r : ℂ) (hr : r ≠ 0)
    (hb : 3 * P.xCoord^2 + W.b₂ * P.xCoord / 2 + W.b₄ / 2 = r^2) :
    ∃ C : VariableChange ℂ, C • W = twoModel ((3 * P.xCoord + W.b₂ / 4) / r) 1 := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq r zero_lt_two
  have hu0 : u ≠ 0 := by
    intro h
    apply hr
    rw [← hu, h, zero_pow two_ne_zero]
  refine ⟨(⟨Units.mk0 u hu0, 0, 0, 0⟩ : VariableChange ℂ) *
    ⟨1, P.xCoord, -W.a₁ / 2, P.yCoord⟩, ?_⟩
  rw [mul_smul, normalized_two P hP hn, hb, ← hu, variableChange_def]
  ext <;> simp [twoModel, Units.val_inv_eq_inv_val] <;> field_simp

theorem apart15 (F : Domain) (hd : NumberField.discr F.K = -15)
    {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]
    (a : 𝓞 F.K →+* Endo W) (φ : Isogeny W.toAffine V.toAffine) (hφ : φ.degree = 2)
    (P : W.toAffine.Point) (Q : V.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hn : -P = P) (hm : -Q = Q) (r s : ℂ) (hr : r ≠ 0) (hs : s ≠ 0)
    (hb : 3 * P.xCoord^2 + W.b₂ * P.xCoord / 2 + W.b₄ / 2 = r^2)
    (hc : 3 * Q.xCoord^2 + V.b₂ * Q.xCoord / 2 + V.b₄ / 2 = s^2) :
    (3 * P.xCoord + W.b₂ / 4) / r ≠ (3 * Q.xCoord + V.b₂ / 4) / s := by
  intro h
  obtain ⟨C, hC⟩ := rescale_marked P hP hn r hr hb
  obtain ⟨D, hD⟩ := rescale_marked Q hQ hm s hs hc
  have he : (C⁻¹ * D) • V = W := by
    rw [mul_smul, hD, ← h, ← hC, inv_smul_smul]
  apply no_loop15 F hd a ((variableChangeIsogeny _ he).comp φ)
  rw [degree_comp, degree_variableChangeIsogeny, hφ, one_mul]

#print axioms apart15

end PrimeTwists.Congruent
