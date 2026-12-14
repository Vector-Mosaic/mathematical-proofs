import TwoScale
import ECChangeCoords

/-!
# Invariance of the level-32 coordinates under isomorphism

All differences in the three consecutive ratios use the same reference
point 16T. The translation in a change of variables cancels from each
difference, and its unit contributes the same square to all four.
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic.Specialize
open scoped Classical WeierstrassCurve

theorem iso32 {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 1)
    (T : W.toAffine.Point) (ht : addOrderOf T = 32) :
    x32 V (φ.toPointHom T) = x32 W T ∧ y32 V (φ.toPointHom T) = y32 W T := by
  obtain ⟨C, hC, he⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one φ hd
  let c := (C.u : ℂ)^2
  have hc : c ≠ 0 := pow_ne_zero _ C.u.ne_zero
  have hx (k : ℕ) (hk : ¬32 ∣ k) :
      (k • T).xCoord = c * (k • φ.toPointHom T).xCoord + C.r := by
    have hT : k • T ≠ 0 := by rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, ht]; exact hk
    have hφ : φ.toPointHom (k • T) ≠ 0 := by
      intro hz
      have h := pointMap_dual_pointMap φ (k • T)
      rw [Hom.pointMap_ofIsogeny_eq_toPointHom φ, hz, Hom.pointMap_zero, hd, one_smul] at h
      exact hT h.symm
    rw [← map_nsmul]
    exact ((changed_iff C hC _ hT _ hφ).mpr (by rw [he])).1
  have hg (k : ℕ) (hk : ¬32 ∣ k) :
      (k • T).xCoord - ((16 : ℕ) • T).xCoord =
        c * ((k • φ.toPointHom T).xCoord - ((16 : ℕ) • φ.toPointHom T).xCoord) := by
    rw [hx k hk, hx 16 (by decide), mul_sub, add_sub_add_right_eq_sub]
  simp only [x32, y32, t8, t16, t32, gap, ← mul_smul, Nat.reduceMul,
    hg 8 (by decide), hg 4 (by decide), hg 2 (by decide), hg 1 (by decide),
    ratio_scale hc, later_scale hc, last_scale hc, and_self]

#print axioms iso32

end PrimeTwists.Congruent
