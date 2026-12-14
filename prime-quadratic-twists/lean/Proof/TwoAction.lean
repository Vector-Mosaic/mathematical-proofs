import ECLevelSplit
import ECTorsionSpan

/-!
# The degree-two transition on a cyclic CM subgroup of order 32

The ideal cut out by the character modulo two kills a kernel point
of its inclusion isogeny. Uniqueness of the corresponding line at
level two identifies the kernel on the cyclic subgroup. The dual
then determines the exact order of the image, and uniqueness at
level sixteen identifies its generator up to a unit.
-/

namespace PrimeTwists.Congruent
open Canonical Elliptic TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {F : Canonical.Domain} {ρ : 𝓞 F.K →+* ℂ}
    {W V : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic]

private theorem lower_split (hs : SplitField 32 F) {n : ℕ} (hn : n ∣ 32) :
    SplitField n F :=
  ⟨hs.1, hs.2.1, fun p hp => hs.2.2 p (Nat.primeFactors_mono hn (by decide) hp)⟩

private def lower_char {n : ℕ} (hn : n ∣ 32) (q : 𝓞 F.K →ₐ[ℤ] ZMod 32) :
    𝓞 F.K →ₐ[ℤ] ZMod n :=
  (ZMod.castHom hn (ZMod n)).toIntAlgHom.comp q

private theorem lower_line {n : ℕ} (hn : n ∣ 32) {q : 𝓞 F.K →ₐ[ℤ] ZMod 32}
    {a : 𝓞 F.K →+* Endo W} {U : W.toAffine.Point} (hu : addOrderOf U = n)
    (hl : Line (F := F) a q U) : Line (F := F) a (lower_char (F := F) hn q) U := by
  intro z t ht
  let m : ℤ := (q z).val
  have hm : q z = (m : ZMod 32) := by
    rw [show m = _ from rfl, Int.cast_natCast, ZMod.natCast_zmod_val]
  change (ZMod.castHom hn (ZMod n)) (q z) = t at ht
  rw [hm, map_intCast] at ht
  rw [hl z m hm, ← sub_eq_zero, ← sub_smul, ← addOrderOf_dvd_iff_zsmul_eq_zero,
    hu, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ht, sub_self]

private theorem line_multiple {q : 𝓞 F.K →ₐ[ℤ] ZMod 32} {a : 𝓞 F.K →+* Endo W}
    {U : W.toAffine.Point} (hl : Line (F := F) a q U) (n : ℕ) :
    Line (F := F) a q (n • U) := by
  intro z t ht
  rw [Hom.pointMap_nsmul, hl z t ht, smul_comm]

private theorem order_multiple {G : Type} [AddCommGroup G] {U : G}
    (hu : addOrderOf U = 32) : addOrderOf ((16 : ℕ) • U) = 2 ∧
      addOrderOf ((2 : ℕ) • U) = 16 := by
  have hf : IsOfFinAddOrder U := addOrderOf_ne_zero_iff.mp (by omega)
  rw [hf.addOrderOf_nsmul U, hf.addOrderOf_nsmul U, hu]
  decide

private theorem kernel_line (a : 𝓞 F.K →+* Endo W) (q : 𝓞 F.K →ₐ[ℤ] ZMod 2)
    (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (hf : ∀ z ∈ RingHom.ker q.toRingHom, z ≠ 0 →
        ∃ d : Isogeny V.toAffine W.toAffine, a z = Hom.ofIsogeny (d.comp φ)) :
    ∃ U : W.toAffine.Point, addOrderOf U = 2 ∧ Line (F := F) a q U ∧ φ.toPointHom U = 0 := by
  have hcard : 2 ∣ Nat.card φ.toPointHom.ker := by
    rw [φ.card_ker_toPointHom_eq_degree, hd]
  obtain ⟨U,hu⟩ := exists_prime_addOrderOf_dvd_card' 2 hcard
  refine ⟨U.val, (addOrderOf_injective φ.toPointHom.ker.subtype Subtype.val_injective U).trans hu,
    ?_, U.property⟩
  intro z t ht
  have hk : z - t ∈ RingHom.ker q.toRingHom := by
    change q (z - t) = 0
    rw [map_sub, map_intCast, ht, sub_self]
  rw [← scalar_point, ← map_intCast a, ← map_sub]
  by_cases h : z - (t : 𝓞 F.K) = 0
  · rw [h, map_zero, Hom.zero_pointMap]
  obtain ⟨d,he⟩ := hf _ hk h
  rw [he, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
    Hom.pointMap_ofIsogeny_eq_toPointHom φ, show φ.toPointHom U.val = 0 from U.property,
    Hom.pointMap_zero]

private theorem image_order (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (U : W.toAffine.Point) (hu : addOrderOf U = 32) (hk : φ.toPointHom ((16 : ℕ) • U) = 0) :
    addOrderOf (φ.toPointHom U) = 16 := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, hk]
  · rw [← (order_multiple hu).2, addOrderOf_dvd_iff_nsmul_eq_zero, ← hd,
      ← pointMap_dual_pointMap φ U, Hom.pointMap_ofIsogeny_eq_toPointHom φ,
      ← Hom.pointMap_nsmul, addOrderOf_nsmul_eq_zero, Hom.pointMap_zero]

/-- One ideal of norm two realizes the cyclic transition at every ideal class. -/
theorem two_action (hs : SplitField 32 F) (q : 𝓞 F.K →ₐ[ℤ] ZMod 32)
    (D : Family ℂ F ρ) (T : ∀ i, (D.W i).toAffine.Point) (ht : ∀ i, addOrderOf (T i) = 32)
    (hl : ∀ i, Line (F := F) (D.action i) q (T i)) :
    ∃ I : F.A, Ideal.absNorm I.val = 2 ∧ ∀ i j, j = ClassGroup.mk0 I * i →
      ∃ φ : Isogeny (D.W j).toAffine (D.W i).toAffine, φ.degree = 2 ∧
        φ.toPointHom ((16 : ℕ) • T j) = 0 ∧ ∃ k : ℕ, k.Coprime 16 ∧
        φ.toPointHom (T j) = k • ((2 : ℕ) • T i) := by
  have d2 : 2 ∣ (32 : ℕ) := by decide
  have d16 : 16 ∣ (32 : ℕ) := by decide
  let q₂ := lower_char (F := F) d2 q
  let q₁₆ := lower_char (F := F) d16 q
  have hn := norm_ker (F := F) q₂.toRingHom
  let I : F.A := ⟨RingHom.ker q₂.toRingHom, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
    (hn.trans_ne (by decide))⟩
  refine ⟨I, hn, ?_⟩
  intro i j hij
  obtain ⟨φ,hφ,hlin,hfac⟩ := D.inclusion I i j hij
  have hd : φ.degree = 2 := hφ.trans hn
  obtain ⟨U,hu,hlu,hk⟩ := kernel_line (F := F) (D.action j) q₂ φ hd hfac
  have h16 := (order_multiple (ht j)).1
  have hl16 := lower_line d2 h16 (line_multiple (hl j) 16)
  obtain ⟨m,hm⟩ := line_multiples (D.action j) (lower_split hs d2) (by norm_num) q₂ _ _
    h16 hu hl16 hlu
  have hk' : φ.toPointHom ((16 : ℕ) • T j) = 0 := by rw [hm, map_zsmul, hk, smul_zero]
  refine ⟨φ, hd, hk', ?_⟩
  have hv := image_order φ hd (T j) (ht j) hk'
  have hlv := hlin.maps (hl j)
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom] at hlv
  have h2 := (order_multiple (ht i)).2
  exact unit_multiple h2 hv
    (line_multiples (D.action i) (lower_split hs d16) (by norm_num) q₁₆ _ _ hv h2
      (lower_line d16 hv hlv) (lower_line d16 h2 (line_multiple (hl i) 2)))

#print axioms two_action
end PrimeTwists.Congruent
