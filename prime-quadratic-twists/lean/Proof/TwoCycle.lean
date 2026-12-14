import TwoMap
import TwoAction
import FifteenApart
import PeriodFifteen

/-!
# A two-cycle with complex multiplication by the order of discriminant −15
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine Elliptic
open scoped Classical WeierstrassCurve

open Canonical
open scoped NumberField
variable {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]

private theorem apart (F : Domain) (hd : NumberField.discr F.K = -15)
    (a : 𝓞 F.K →+* Endo W) (φ : Isogeny W.toAffine V.toAffine) (hφ : φ.degree = 2)
    (T : W.toAffine.Point) (U : V.toAffine.Point) (ht : addOrderOf T = 8)
    (hu : addOrderOf U = 8) : t8 W T ≠ t8 V U := by
  have h4 := ord_double (n := 4) ht
  have h4' := ord_double (n := 4) hu
  have h2 := ord_double (n := 2) h4
  have h2' := ord_double (n := 2) h4'
  obtain ⟨hr,hb⟩ := four_data _ h4
  obtain ⟨hs,hc⟩ := four_data _ h4'
  have ha : a4 W (2 • T) ≠ a4 V (2 • U) := by
    simp only [a4,gap,one_smul]
    exact apart15 F hd a φ hφ _ _ (order_ne_zero h2 (by decide)) (order_ne_zero h2' (by decide))
      (neg2 h2) (neg2 h2') _ _ hr hs hb hc
  intro he
  have hh := (level8 W _ ht).2
  rw [he, (level8 V _ hu).2] at hh
  apply ha
  linear_combination -hh / 4

private theorem advance {T : W.toAffine.Point} {U : V.toAffine.Point}
    (ht : addOrderOf T = 32) (hu : addOrderOf U = 32)
    (φ : Isogeny W.toAffine V.toAffine) (hφ : φ.degree = 2)
    (hk : φ.toPointHom (16 • T) = 0) (k : ℕ) (h : k.Coprime 16)
    (ht' : φ.toPointHom T = k • (2 • U)) :
    t16 W (2 • T) = t8 V (4 • U) ∧ t32 W T = t16 V (2 • U) := by
  have h16 := ord_double (n := 16) hu
  constructor
  · rw [shift16 φ hφ _ (ord_double (n := 16) ht) (by rw [← mul_smul]; exact hk),
      map_nsmul,ht',smul_comm (2 : ℕ) k,gen8 (ord_double (n := 8) h16) (h.of_dvd_right (by decide)),
      ← mul_smul]
    rfl
  · rw [shift32 φ hφ _ ht hk, ht',gen16 h16 h]

/-- The two input pairs are related in both directions, with images
of generators equal to generators on the truncated target pair. -/
theorem two_cycle (F : Domain) (hd : NumberField.discr F.K = -15)
    (a : 𝓞 F.K →+* Endo W) (T : W.toAffine.Point) (U : V.toAffine.Point)
    (ht : addOrderOf T = 32) (hu : addOrderOf U = 32)
    (h : ∃ φ : Isogeny W.toAffine V.toAffine, φ.degree = 2 ∧ φ.toPointHom (16 • T) = 0 ∧
      ∃ k : ℕ, k.Coprime 16 ∧ φ.toPointHom T = k • (2 • U))
    (h' : ∃ φ : Isogeny V.toAffine W.toAffine, φ.degree = 2 ∧ φ.toPointHom (16 • U) = 0 ∧
      ∃ k : ℕ, k.Coprime 16 ∧ φ.toPointHom U = k • (2 • T)) :
    (image32 W T - image32 V U).xCoord = 5/4 := by
  obtain ⟨φ,hφ,hk,k,hc,he⟩ := h
  obtain ⟨ψ,hψ,hl,l,hd',hf⟩ := h'
  obtain ⟨hw,hx⟩ := advance ht hu φ hφ hk k hc he
  obtain ⟨hv,hy⟩ := advance hu ht ψ hψ hl l hd' hf
  have h8 : addOrderOf (4 • T) = 8 := by
    simpa only [← mul_smul,Nat.reduceMul] using ord_double (n := 8) (ord_double (n := 16) ht)
  have h8' : addOrderOf (4 • U) = 8 := by
    simpa only [← mul_smul,Nat.reduceMul] using ord_double (n := 8) (ord_double (n := 16) hu)
  have hn := apart F hd a φ hφ _ _ h8 h8'
  have r := tower W T ht
  have s := tower V U hu
  rw [hw,hx,hv] at r
  rw [hv,hy,hw] at s
  obtain ⟨_,hP,hP'⟩ := image_coords W T ht
  obtain ⟨_,hQ,hQ'⟩ := image_coords V U hu
  rw [x32,hw] at hP
  rw [x32,hv] at hQ
  rw [y32,hw,hx,hv] at hP'
  rw [y32,hv,hy,hw] at hQ'
  exact period_fifteen _ _ r.first s.first hn r.left s.left _ _ hP hP' hQ hQ'

#print axioms two_cycle

end PrimeTwists.Congruent
