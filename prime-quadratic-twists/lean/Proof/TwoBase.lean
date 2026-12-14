import TwoOrder

/-!
# Equations of the first two levels of the tower
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

variable {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]

def a4 (W : WeierstrassCurve ℂ) (T : W.toAffine.Point) : ℂ :=
  (3 * (2 • T).xCoord + W.b₂ / 4) / gap W T 1 2

theorem data8 (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (T : W.toAffine.Point) (ht : addOrderOf T = 8) (hk : φ.toPointHom (4 • T) = 0) :
    t8 W T ≠ 0 ∧ t8 W T ^ 2 = 4 * (a4 W (2 • T) + 2) ∧
      a4 V (φ.toPointHom T) = (a4 W (2 • T) + 6) / t8 W T := by
  obtain ⟨hr,c,hc,ha,hb,hg⟩ := calcGap (n := 2) φ hd T ht (by decide) hk
  have h4 := half_image (n := 4) φ hd T ht hk
  obtain ⟨hn,eq⟩ := four_data _ h4
  have H : (φ.toPointHom T).xCoord - (2 • φ.toPointHom T).xCoord =
      c * (t8 W T * gap W T 2 4) := by
    have he := hg 1 (by decide) (by decide)
    rw [show (2 * 2 : ℕ) = 4 by rfl] at he
    rw [t8,ratio,div_mul_cancel₀ _ (show gap W T 2 4 ≠ 0 from hr), ← he,gap,one_smul]
  rw [map_nsmul] at ha hb
  rw [eq, H] at hb
  have ht8 : t8 W T ≠ 0 := by
    intro he
    apply hn
    rw [H,he,zero_mul,mul_zero]
  have he : a4 W (2 • T) = (3 * (4 • T).xCoord + W.b₂ / 4) / gap W T 2 4 := by
    rw [a4,gap,one_smul,← mul_smul]
    rfl
  refine ⟨ht8, ?_, ?_⟩
  · rw [he]
    change (c * (t8 W T * gap W T 2 4)) ^ 2 =
      c^2 * 4 * gap W T 2 4 * ((3 * (4 • T).xCoord + W.b₂ / 4) + 2 * gap W T 2 4) at hb
    have hr' : gap W T 2 4 ≠ 0 := hr
    field_simp
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hc) hr')
    linear_combination hb
  · rw [he, a4,gap,one_smul,H,ha]
    change c * (3 * (4 • T).xCoord + W.b₂ / 4 + 6 * gap W T 2 4) / _ = _
    have hr' : gap W T 2 4 ≠ 0 := hr
    field_simp

theorem level8 (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (T : W.toAffine.Point) (ht : addOrderOf T = 8) :
    t8 W T ≠ 0 ∧ t8 W T ^ 2 = 4 * (a4 W (2 • T) + 2) := by
  obtain ⟨V,_,φ,hd,hk⟩ := two_quotient _ (ord_half (n := 4) ht (by decide))
  have h := data8 φ hd _ ht hk
  exact ⟨h.1,h.2.1⟩

end PrimeTwists.Congruent
