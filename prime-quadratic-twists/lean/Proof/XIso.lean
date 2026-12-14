import XBase
import ECChangeCoords
import ECValues
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Isomorphisms and Frobenius on the normalized coordinates at level 11

The x-coordinate of every nonzero point changes by the same affine
transformation. It cancels from the ratio provided the three points
used in the ratio are all affine.
-/

noncomputable section
namespace PrimeTwists.Marked11

open Elliptic Elliptic.Specialize TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] [DecidableEq K] {W V : WeierstrassCurve K}

theorem mark_neg (T : W.toAffine.Point) : mark (-T) = mark T := by
  simp only [mark, gap, ratio, smul_neg, Point.xCoord_neg]

variable [IsAlgClosed K] [W.IsElliptic] [V.IsElliptic]

omit [DecidableEq K] [IsAlgClosed K] [W.IsElliptic] [V.IsElliptic] in
private theorem sep_one (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1) :
    Sep e := by
  apply (inseparableDegree_eq_one_iff_isSeparable _).mp
  have hd := e.separableDegree_mul_inseparableDegree
  rw [he, mul_eq_one] at hd
  exact hd.2

private theorem iso_affine (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1) :
    ∃ c l : K, c ≠ 0 ∧ ∀ P : W.toAffine.Point, P ≠ 0 →
      P.xCoord = c * (e.toPointHom P).xCoord + l := by
  have hs := sep_one e he
  have hne (P : W.toAffine.Point) (hP : P ≠ 0) : e.toPointHom P ≠ 0 := by
    rw [← Hom.pointMap_ofIsogeny_eq_toPointHom]
    intro hz
    have hd := pointMap_dual_pointMap e P
    rw [hz, Hom.pointMap_zero, he, one_smul] at hd
    exact hP hd.symm
  obtain ⟨C, h, rfl⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one e he
  refine ⟨(C.u : K)^2, C.r, pow_ne_zero _ C.u.ne_zero, fun P hP => ?_⟩
  exact ((changed_iff C h P hP _ (hne P hP)).mpr rfl).1

omit [DecidableEq K] [IsAlgClosed K] in
private theorem cancel_affine (c l x y z : K) (hc : c ≠ 0) :
    ((c * x + l) - (c * z + l)) / ((c * y + l) - (c * z + l)) = (x-z)/(y-z) := by
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ hc]

theorem ratio_iso (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1)
    (T R : W.toAffine.Point) (hT : (2 : ℕ) • T ≠ 0) (hR : R ≠ 0) :
    ratio (e.toPointHom T) (e.toPointHom R).xCoord = ratio T R.xCoord := by
  obtain ⟨c, l, hc, hx⟩ := iso_affine e he
  have h₁ : T ≠ 0 := by rintro rfl; simp at hT
  rw [ratio, ratio, ← map_nsmul, hx R hR, hx _ hT, hx _ h₁, cancel_affine _ _ _ _ _ hc]

theorem mark_iso (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1)
    (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    mark (e.toPointHom T) = mark T := by
  have h₂ : (2 : ℕ) • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by rw [ht]; decide)
  have h₃ : (3 : ℕ) • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by rw [ht]; decide)
  have h₄ : (4 : ℕ) • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by rw [ht]; decide)
  rw [mark, mark, gap, gap, gap, gap, ← map_nsmul, ← map_nsmul,
    ratio_iso e he T _ h₂ h₃, ratio_iso e he T _ h₂ h₄]

theorem mark_iso_pointMap (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1)
    (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    mark ((Hom.ofIsogeny e).pointMap T) = mark T := by
  have hs := sep_one e he
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom, mark_iso e he T ht]

theorem out_iso (e : Isogeny W.toAffine V.toAffine) (he : e.degree = 1)
    (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    out (e.toPointHom T) = out T := by
  have hm := mark_iso e he T ht
  unfold mark at hm
  obtain ⟨h₃, h₄⟩ := Prod.mk.inj hm
  rw [out, out, h₃, h₄]

/-- The points fixed by the endomorphism all have x-coordinates
on which field Frobenius acts by the same affine transformation.
Factor directly through one iterate of relative Frobenius. -/
private theorem fixed_affine {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    (π : Endo W) (hd : π.degree = p) (hπ : tangent W π = 0) :
    ∃ c l : K, c ≠ 0 ∧ ∀ R : W.toAffine.Point, R ≠ 0 → π.pointMap R = R →
      R.xCoord ^ p = c * R.xCoord + l := by
  rcases π.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · exact (hp.out.ne_zero (hd.symm.trans Hom.degree_zero)).elim
  rw [Hom.degree_ofIsogeny] at hd
  have hi : φ.inseparableDegree = p := by
    have hv : φ.inseparableDegree ∣ p := by
      rw [← hd, ← φ.separableDegree_mul_inseparableDegree]
      exact dvd_mul_left _ _
    refine (hp.out.eq_one_or_self_of_dvd _ hv).resolve_left fun h => ?_
    have hn := (isSeparable_iff_pullbackDifferential_ne_zero φ).mp
      (φ.inseparableDegree_eq_one_iff_isSeparable.mp h)
    rw [← Hom.pullbackDifferential_ofIsogeny, tangent_spec, hπ, zero_smul] at hn
    exact hn rfl
  have hfield := (fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff
    p φ (n := 1)).mpr (by rw [pow_one, hi])
  obtain ⟨e, he, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le _ _).mpr hfield
  have he₁ : e.degree = 1 := by
    rw [← he, degree_comp, degree_iterateRelativeFrobeniusIsogeny, pow_one] at hd
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (hd.trans (one_mul p).symm)
  have hs := sep_one (W := W.map (iterateFrobenius K p 1)) e he₁
  obtain ⟨c, l, hc, hx⟩ := iso_affine (W := W.map (iterateFrobenius K p 1)) e he₁
  refine ⟨c, l, hc, fun R hR hfix => ?_⟩
  rw [← he, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap,
    Hom.pointMap_ofIsogeny_eq_toPointHom e] at hfix
  have hne : (Hom.ofIsogeny (iterateRelativeFrobeniusIsogeny p W.toAffine 1)).pointMap R ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hfix
    exact hR hfix.symm
  have h := hx _ hne
  rw [hfix, pointMap_iterateRelativeFrobeniusIsogeny, Point.xCoord_mapAlong,
    iterateFrobenius_one, frobenius_def] at h
  exact h

section PrimeField

variable [CharP K 103]

theorem ratio_pow (π : Endo W) (hd : π.degree = 103) (hπ : tangent W π = 0)
    (T : W.toAffine.Point) (hT : addOrderOf T = 11) (hfix : π.pointMap T = T)
    (H : W.toAffine.Point) (hH : H ≠ 0) (hfixH : π.pointMap H = H) :
    (ratio T H.xCoord) ^ 103 = ratio T H.xCoord := by
  let _ : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  obtain ⟨c, l, hc, hx⟩ := fixed_affine π hd hπ
  have h₂ : (2 : ℕ) • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by rw [hT]; decide)
  have h₁ : T ≠ 0 := by rintro rfl; simp at h₂
  have hfix₂ : π.pointMap ((2 : ℕ) • T) = (2 : ℕ) • T := by rw [Hom.pointMap_nsmul, hfix]
  rw [← frobenius_def, ratio, map_div₀, map_sub, map_sub]
  simp only [frobenius_def, hx H hH hfixH, hx T h₁ hfix, hx _ h₂ hfix₂]
  exact cancel_affine _ _ _ _ _ hc

theorem mark_pow (π : Endo W) (hd : π.degree = 103) (hπ : tangent W π = 0)
    (T : W.toAffine.Point) (hT : addOrderOf T = 11) (hfix : π.pointMap T = T) :
    (mark T).1 ^ 103 = (mark T).1 ∧ (mark T).2 ^ 103 = (mark T).2 := by
  have hfix' (j : ℕ) : π.pointMap (j • T) = j • T := by rw [Hom.pointMap_nsmul, hfix]
  have h₃ : (3 : ℕ) • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by rw [hT]; decide)
  have h₄ : (4 : ℕ) • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by decide) (by rw [hT]; decide)
  exact ⟨ratio_pow π hd hπ T hT hfix _ h₃ (hfix' 3), ratio_pow π hd hπ T hT hfix _ h₄ (hfix' 4)⟩

variable [Algebra (ZMod 103) K]

omit [DecidableEq K] [IsAlgClosed K] [CharP K 103] in
private theorem lift_pow {x : K} (h : x ^ 103 = x) :
    ∃ a : ZMod 103, x = algebraMap (ZMod 103) K a := by
  let _ : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  have ha : x ^ Fintype.card (ZMod 103) = x := by rwa [ZMod.card]
  obtain ⟨a, ha⟩ := (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap
    (K := ZMod 103) x).mp ha
  exact ⟨a, ha.symm⟩

theorem ratio_lift (π : Endo W) (hd : π.degree = 103) (hπ : tangent W π = 0)
    (T : W.toAffine.Point) (hT : addOrderOf T = 11) (hfix : π.pointMap T = T)
    (H : W.toAffine.Point) (hH : H ≠ 0) (hfixH : π.pointMap H = H) :
    ∃ e : ZMod 103, ratio T H.xCoord = algebraMap (ZMod 103) K e :=
  lift_pow (ratio_pow π hd hπ T hT hfix H hH hfixH)

theorem mark_lift (π : Endo W) (hd : π.degree = 103) (hπ : tangent W π = 0)
    (T : W.toAffine.Point) (hT : addOrderOf T = 11) (hfix : π.pointMap T = T) :
    ∃ a b : ZMod 103, mark T = (algebraMap (ZMod 103) K a, algebraMap (ZMod 103) K b) := by
  obtain ⟨ha, hb⟩ := mark_pow π hd hπ T hT hfix
  obtain ⟨a, h₁⟩ := lift_pow ha
  obtain ⟨b, h₂⟩ := lift_pow hb
  exact ⟨a, b, Prod.ext h₁ h₂⟩

end PrimeField

#print axioms ratio_pow
#print axioms mark_pow
#print axioms ratio_lift
#print axioms mark_lift

#print axioms mark_neg
#print axioms ratio_iso
#print axioms mark_iso
#print axioms mark_iso_pointMap
#print axioms out_iso

end PrimeTwists.Marked11
