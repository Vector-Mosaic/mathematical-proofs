import TwoAdvance

/-!
# Independence of the cyclic generator
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

variable {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]

variable {k : ℕ} {T : W.toAffine.Point}

theorem gen8 (ht : addOrderOf T = 8) (hk : k.Coprime 8) :
    t8 W (k • T) = t8 W T := by
  have h4 := ord_half (n := 4) ht (by decide)
  have h2 := ord_double (n := 4) ht
  have hn4 := order_ne_zero h4 (by decide)
  obtain ⟨V,_,φ,hd,hker⟩ := two_quotient _ h4
  obtain ⟨_,_,c,hc,_,_,hg⟩ := two_gaps φ hd (4 • T) (2 • T) hn4 hker
    (by rw [← mul_smul]; rfl)
  have h8 {U : W.toAffine.Point} (h : addOrderOf U = 8) :
      c * nextGap (gap W T 2 4) (U.xCoord - (4 • T).xCoord) =
        (φ.toPointHom U).xCoord - (φ.toPointHom (2 • T)).xCoord := by
    have he : U ≠ 4 • T := by rintro rfl; omega
    rw [hg U (order_ne_zero h (by decide)) he,gap,nextGap,mul_div_assoc]
  have hk4 : k.Coprime 4 := hk.of_dvd_right (by decide)
  have h2' := order4_x (2 • T) ((addOrderOf_dvd_iff_nsmul_eq_zero).mp h2.dvd) hk4
  have h4' := order4_x (4 • T)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp (h4.dvd.trans (by decide))) hk4
  have hv := half_image (n := 4) φ hd _ ht hker
  have hj := order4_x (φ.toPointHom T)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp hv.dvd) hk4
  have he : nextGap (gap W T 2 4) ((k • T).xCoord - (4 • T).xCoord) =
      nextGap (gap W T 2 4) (T.xCoord - (4 • T).xCoord) := by
    apply mul_left_cancel₀ hc
    rw [h8 (generator_order ht (by decide) hk), h8 ht, map_nsmul, hj]
  simp only [gap] at he
  simp only [t8, ratio, gap, one_smul, smul_comm (2 : ℕ) k, smul_comm (4 : ℕ) k,
    h2', h4', he]

theorem gen16 (ht : addOrderOf T = 16) (hk : k.Coprime 16) :
    t16 W (k • T) = t16 W T := by
  obtain ⟨V,_,φ,hd,hker⟩ := two_quotient _ (ord_half (n := 8) ht (by decide))
  have h' := half_image (n := 8) φ hd T ht hker
  rw [shift16 φ hd _ ht hker,
    shift16 φ hd _ (generator_order ht (by decide) hk) (by rw [smul_comm, map_nsmul,
      hker, nsmul_zero]), map_nsmul]
  exact gen8 h' (hk.of_dvd_right (by decide))

theorem gen32 (ht : addOrderOf T = 32) (hk : k.Coprime 32) :
    t32 W (k • T) = t32 W T := by
  obtain ⟨V,_,φ,hd,hker⟩ := two_quotient _ (ord_half (n := 16) ht (by decide))
  have h' := half_image (n := 16) φ hd T ht hker
  rw [shift32 φ hd _ ht hker,
    shift32 φ hd _ (generator_order ht (by decide) hk) (by rw [smul_comm, map_nsmul,
      hker, nsmul_zero]), map_nsmul]
  exact gen16 h' (hk.of_dvd_right (by decide))

theorem generator32 (ht : addOrderOf T = 32) (hk : k.Coprime 32) :
    x32 W (k • T) = x32 W T ∧ y32 W (k • T) = y32 W T := by
  have h2 := gen16 (ord_double (n := 16) ht) (hk.of_dvd_right (by decide))
  have h4 : addOrderOf (4 • T) = 8 :=
    (addOrderOf_nsmul_of_dvd (by decide) (by rw [ht]; decide)).trans (by rw [ht])
  have h4' := gen8 h4 (hk.of_dvd_right (by decide))
  simp only [x32,y32, smul_comm (2 : ℕ) k, smul_comm (4 : ℕ) k, h2,h4',gen32 ht hk,and_self]

#print axioms generator32

end PrimeTwists.Congruent
