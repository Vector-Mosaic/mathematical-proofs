import TwoScale
import TwoGaps
import ECVeluCoords

/-!
# Orders along a cyclic chain
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

variable {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]
open Elliptic.Specialize

theorem two_quotient (P : W.toAffine.Point) (hP : addOrderOf P = 2) :
    ∃ (V : WeierstrassCurve ℂ) (_ : V.IsElliptic)
      (φ : Isogeny W.toAffine V.toAffine), φ.degree = 2 ∧ φ.toPointHom P = 0 := by
  let G := AddSubgroup.zmultiples ((Point.equivBaseChangeSelf W.toAffine) P)
  have hG : Nat.card G = 2 := by
    rw [Nat.card_zmultiples, (Point.equivBaseChangeSelf W.toAffine).addOrderOf_eq, hP]
  let : Finite G := Nat.finite_of_card_ne_zero (hG.trans_ne (by decide))
  let V := veluCurve W.toAffine G
  let φ : Isogeny W.toAffine V.toAffine := veluIsogeny W.toAffine G
  refine ⟨V, inferInstance, φ, (degree_veluIsogeny W.toAffine G).trans hG,
    (φ.mem_ker_iff_toPointHom_eq_zero P).mp ?_⟩
  rw [show φ.ker = G from ker_veluIsogeny W.toAffine G]
  exact AddSubgroup.mem_zmultiples _

variable {G : Type} [AddCommGroup G] {U : G} {n k : ℕ}

theorem generator_order (h : addOrderOf U = n) (hn : n ≠ 0) (hk : k.Coprime n) :
    addOrderOf (k • U) = n := by
  have hf := addOrderOf_ne_zero_iff.mp (h.trans_ne hn)
  rw [hf.addOrderOf_nsmul, h, hk.symm.gcd_eq_one, Nat.div_one]

theorem order_ne_zero (h : addOrderOf U = n) (hn : n ≠ 1) : U ≠ 0 := by
  rintro rfl
  exact hn (h.symm.trans addOrderOf_zero)

theorem neg2 (h : addOrderOf U = 2) : -U = U := by
  have he : 2 • U = (0 : G) := h ▸ addOrderOf_nsmul_eq_zero U
  exact neg_eq_iff_add_eq_zero.mpr (by simpa only [two_nsmul] using he)

theorem ord_half (h : addOrderOf U = 2*n) (hn : n ≠ 0) :
    addOrderOf (n • U) = 2 := by
  rw [addOrderOf_nsmul_of_dvd hn (by rw [h]; exact dvd_mul_left _ _), h,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn)]

theorem ord_double (h : addOrderOf U = 2*n) :
    addOrderOf ((2 : ℕ) • U) = n := by
  rw [addOrderOf_nsmul_of_dvd (by decide) (by rw [h]; exact dvd_mul_right _ _), h,
    Nat.mul_div_cancel_left _ (by decide)]

theorem half_image (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (T : W.toAffine.Point) (ht : addOrderOf T = 2*n) (hk : φ.toPointHom (n • T) = 0) :
    addOrderOf (φ.toPointHom T) = n := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, hk]
  · rw [← ord_double ht, addOrderOf_dvd_iff_nsmul_eq_zero, ← hd,
      ← pointMap_dual_pointMap φ T, Hom.pointMap_ofIsogeny_eq_toPointHom φ,
      ← Hom.pointMap_nsmul, addOrderOf_nsmul_eq_zero, Hom.pointMap_zero]

omit [W.IsElliptic] in
/-- Any unit modulo four acts through a sign on points of order
dividing four, hence leaves their abscissa unchanged. -/
theorem order4_x (P : W.toAffine.Point) (hP : (4 : ℕ) • P = 0) (hk : k.Coprime 4) :
    (k • P).xCoord = P.xCoord := by
  have hmod : k % 4 = 1 ∨ k % 4 = 3 := by
    have hg := hk.gcd_eq_one
    rw [Nat.gcd_comm, Nat.gcd_rec] at hg
    have h₁ : k % 4 ≠ 0 := by intro h; rw [h] at hg; contradiction
    have h₂ : k % 4 ≠ 2 := by intro h; rw [h] at hg; contradiction
    omega
  conv_lhs => rw [← Nat.mod_add_div k 4, add_smul, mul_comm 4, mul_smul, hP, nsmul_zero, add_zero]
  rcases hmod with h|h
  · rw [h, one_smul]
  · have he : (3 : ℕ) • P = -P :=
      eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact hP)
    rw [h, he, Point.xCoord_neg]

theorem four_data (R : W.toAffine.Point) (hR : addOrderOf R = 4) :
    R.xCoord - (2 • R).xCoord ≠ 0 ∧
    3 * (2 • R).xCoord^2 + W.b₂ * (2 • R).xCoord / 2 + W.b₄ / 2 =
      (R.xCoord - (2 • R).xCoord)^2 := by
  have hP := ord_double (n := 2) hR
  obtain ⟨V,_,φ,hd,hk⟩ := two_quotient _ hP
  have hh := two_gaps φ hd _ R (order_ne_zero hP (by decide)) hk rfl
  exact ⟨hh.1,hh.2.1⟩

theorem calcGap (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (T : W.toAffine.Point) (h : addOrderOf T = 4*n) (hn : n ≠ 0)
    (hk : φ.toPointHom ((2*n) • T) = 0) :
    let R := n • T
    let P := (2*n) • T
    let a := 3 * P.xCoord + W.b₂ / 4
    let r := gap W T n (2*n)
    let A := 3 * (φ.toPointHom R).xCoord + V.b₂ / 4
    let b := 3 * (φ.toPointHom R).xCoord^2 + V.b₂ * (φ.toPointHom R).xCoord / 2 + V.b₄ / 2
    r ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ A = c * (a + 6*r) ∧ b = c^2 * 4*r*(a + 2*r) ∧
      ∀ i : ℕ, 0 < i → i < 2*n →
        gap V (φ.toPointHom T) i n = c * nextGap r (gap W T i (2*n)) := by
  intro R P a r A b
  have hP : addOrderOf P = 2 := ord_half (n := 2*n)
    (by rw [h]; ring) (by omega)
  obtain ⟨hr,_,c,hc,h1,h2,hf⟩ := two_gaps φ hd P R (order_ne_zero hP (by decide)) hk
    (mul_smul _ _ _).symm
  refine ⟨hr,c,hc,h1,h2,?_⟩
  intro i hi hi'
  have h0 {k : ℕ} (h1 : 0 < k) (h2 : k < 4*n) : k • T ≠ 0 := by
    rw [Ne, ← addOrderOf_dvd_iff_nsmul_eq_zero, h]
    exact Nat.not_dvd_of_pos_of_lt h1 h2
  have he : i • T ≠ P := by
    intro eq
    have e : (2*n-i) • T = 0 := by
      apply add_right_cancel (b := i • T)
      rw [← add_smul, Nat.sub_add_cancel hi'.le, zero_add]
      exact eq.symm
    exact h0 (by omega) (by omega) e
  rw [gap, ← map_nsmul, ← map_nsmul, hf _ (h0 hi (by omega)) he,
    nextGap, ← mul_div_assoc]
  rfl

end PrimeTwists.Congruent
