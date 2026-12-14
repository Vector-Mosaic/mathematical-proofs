import TwoBase

/-!
# Advancing a cyclic chain
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

variable {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]

theorem shift16 (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (T : W.toAffine.Point) (ht : addOrderOf T = 16) (hk : φ.toPointHom (8 • T) = 0) :
    t16 W T = t8 V (φ.toPointHom T) := by
  obtain ⟨_,c,hc,_,_,hg⟩ := calcGap (n := 4) φ hd T ht (by decide) hk
  rw [t8, hg 2 (by decide) (by decide), hg 1 (by decide) (by decide), ratio_scale hc]
  rfl

theorem shift32 (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (T : W.toAffine.Point) (ht : addOrderOf T = 32) (hk : φ.toPointHom (16 • T) = 0) :
    t32 W T = t16 V (φ.toPointHom T) := by
  obtain ⟨_,c,hc,_,_,hg⟩ := calcGap (n := 8) φ hd T ht (by decide) hk
  rw [t16, hg 4 (by decide) (by decide), hg 2 (by decide) (by decide),
    hg 1 (by decide) (by decide), later_scale hc]
  rfl

theorem level16 (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (T : W.toAffine.Point) (ht : addOrderOf T = 16) :
    t16 W T ≠ 0 ∧ t8 W (2 • T) * t16 W T ^ 2 = (t8 W (2 • T) + 4)^2 := by
  obtain ⟨V,_,φ,hd,hk⟩ := two_quotient _ (ord_half (n := 8) ht (by decide))
  rw [shift16 φ hd _ ht hk]
  obtain ⟨hu,hu₂,hx⟩ := data8 φ hd (2 • T) (ord_double (n := 8) ht)
    (by rw [← mul_smul]; exact hk)
  rw [map_nsmul] at hx
  obtain ⟨hv,hv₂⟩ := level8 V _ (half_image (n := 8) φ hd _ ht hk)
  refine ⟨hv,?_⟩
  rw [hv₂, hx]
  field_simp
  linear_combination -hu₂

theorem tower (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point)
    (ht : addOrderOf T = 32) : Tower (t8 W (4 • T)) (t16 W (2 • T)) (t32 W T) := by
  obtain ⟨V,_,φ,hd,hk⟩ := two_quotient _ (ord_half (n := 16) ht (by decide))
  have h16 := ord_double (n := 16) ht
  have h8 := ord_double (n := 8) h16
  have h := level16 W _ h16
  have h' := level16 V _ (half_image (n := 16) φ hd _ ht hk)
  have he := shift16 φ hd (2 • T) h16 (by rw [← mul_smul]; exact hk)
  rw [map_nsmul] at he
  rw [← mul_smul] at h8
  rw [← mul_smul] at h
  rw [shift32 φ hd _ ht hk]
  exact ⟨(level8 W _ h8).1, h.1, h'.1, h.2, by rw [he]; exact h'.2⟩

#print axioms tower

end PrimeTwists.Congruent
