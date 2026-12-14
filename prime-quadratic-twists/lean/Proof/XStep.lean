import XGaps
import XIso
import ECVeluCoords

/-!
# Degree-two steps on marked curves

For a separable degree-two quotient Vélu's sum has two terms. Translation
by the nonzero kernel point acts on the shifted abscissa by inversion
times the derivative of the completed cubic. We normalize the resulting
abscissae at the first two multiples of the marked point, then carry the
marking across the degree-one change of target.
-/

noncomputable section
namespace PrimeTwists.Marked11

open Elliptic Elliptic.Specialize TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {K : Type} [Field K] [DecidableEq K] {W V : WeierstrassCurve K}

/-- Each nonzero point killed by two yields a root in the normalized chart. -/
theorem poly_of_double (h2 : (2 : K) ≠ 0) (H : W.toAffine.Point)
    (hH : H ≠ 0) (hh : H + H = 0) (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    poly (gap T 3) (gap T 4) (ratio T H.xCoord) = 0 := by
  have hy := (Point.some_add_self_eq_zero_iff (Point.nonsingular_coords hH)).mp
    (by rw [Point.some_coords hH, hh])
  rw [evalEval_polynomialY] at hy
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2^2 by ring]
    exact pow_ne_zero _ h2
  apply mul_left_cancel₀ (mul_ne_zero h4 (pow_ne_zero 3 (gap_denom_ne T ht)))
  rw [← ratio_equation h2 T ht _ _ (Point.nonsingular_coords hH).1, hy, mul_zero, sq, mul_zero]

private theorem shifted_translation (h2 : (2 : K) ≠ 0) (H : W.toAffine.Point)
    (hH : H ≠ 0) (hh : H + H = 0) (P : W.toAffine.Point) (hP : P ≠ 0)
    (hne : P ≠ H) : (P+H).xCoord - H.xCoord =
      (3*H.xCoord^2 + W.b₂*H.xCoord/2 + W.b₄/2) / (P.xCoord - H.xCoord) := by
  have hx : P.xCoord ≠ H.xCoord := fun h ↦ hne
    ((Point.eq_or_eq_neg_of_xCoord_eq hP hH h).elim id
      (fun he ↦ he.trans (neg_eq_iff_add_eq_zero.mpr hh)))
  have hy := (Point.some_add_self_eq_zero_iff (Point.nonsingular_coords hH)).mp
    (by rw [Point.some_coords hH, hh])
  have h := Point.xCoord_add_sub_mul_sub (Point.nonsingular_coords hH) hy
    (Point.nonsingular_coords hP) hx
  rw [Point.some_coords hP, Point.some_coords hH, evalEval_polynomialX] at h
  rw [evalEval_polynomialY] at hy
  apply (eq_div_iff (sub_ne_zero.mpr hx)).mpr
  apply mul_left_cancel₀ h2
  rw [mul_add, mul_add, mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h2, b₂, b₄]
  linear_combination 2*h - W.a₁*hy

variable [IsAlgClosed K] [W.IsElliptic] [V.IsElliptic]

omit [DecidableEq K] [IsAlgClosed K] in
private theorem degree_two_sep (h2 : (2 : K) ≠ 0) (φ : Isogeny W.toAffine V.toAffine)
    (hd : φ.degree = 2) : Sep φ := by
  refine ((isSeparable_comp_iff φ.dual φ).mp ?_).2
  rw [dual_comp]
  exact (isSeparable_mulByIntIsogeny_iff _ _).mpr (by
    rw [Int.cast_natCast, hd, Nat.cast_ofNat]
    exact h2)

private theorem sum_two (φ : Isogeny W.toAffine V.toAffine) (hs : Sep φ)
    (hd : φ.degree = 2) (H : W.toAffine.Point) (hH : H ≠ 0) (hk : φ.toPointHom H = 0)
    (P : W.toAffine.Point) (hp : φ.toPointHom P ≠ 0) :
    ((veluIsogeny W.toAffine φ.ker).toPointHom P).xCoord =
      P.xCoord + ((P + H).xCoord - H.xCoord) := by
  let _ := Fintype.ofFinite φ.ker
  let U : φ.ker := ⟨H, (φ.mem_ker_iff_toPointHom_eq_zero H).mpr hk⟩
  have hu : (0 : φ.ker) ≠ U := fun h ↦ hH (congrArg Subtype.val h.symm)
  have hcard : ({0, U} : Finset φ.ker) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, φ.card_ker_eq_degree, hd,
      Finset.card_pair hu]
  have hn : P ∉ φ.ker := fun h ↦ hp ((φ.mem_ker_iff_toPointHom_eq_zero P).mp h)
  rw [(velu_coords (W := W) φ.ker P hn).1, ← hcard, Finset.sum_pair hu]
  change (P + 0).xCoord - (0 : W.toAffine.Point).xCoord + _ = _
  rw [add_zero, Point.xCoord_zero, sub_zero]
  rfl

private theorem kernel_double (h2 : (2 : K) ≠ 0) (φ : Isogeny W.toAffine V.toAffine)
    (hd : φ.degree = 2) (H : W.toAffine.Point) (hk : φ.toPointHom H = 0) :
    H + H = 0 := by
  have hs := degree_two_sep h2 φ hd
  rw [← two_nsmul, ← hd, ← pointMap_dual_pointMap φ H,
    Hom.pointMap_ofIsogeny_eq_toPointHom φ, hk, Hom.pointMap_zero]

omit [IsAlgClosed K] [W.IsElliptic] in
private theorem normalize_image (h2 : (2 : K) ≠ 0) (T : W.toAffine.Point) (ht : addOrderOf T = 11) (x e : K) :
    x + (3*e^2 + W.b₂*e/2 + W.b₄/2) / (x-e) = T.xCoord +
      ((2 • T).xCoord - T.xCoord) * veluX (gap T 3) (gap T 4) (ratio T e) (ratio T x) := by
  have h : ratio T x - ratio T e = (x - e) / ((2 • T).xCoord - T.xCoord) := by
    rw [ratio, ratio, ← sub_div, sub_sub_sub_cancel_right]
  have hx : ((2 • T).xCoord - T.xCoord) * ratio T x = x - T.xCoord :=
    mul_div_cancel₀ _ (gap_denom_ne T ht)
  rw [veluX, h, mul_add _ (ratio T x), hx, div_div_eq_mul_div, ← ratio_deriv h2 T ht e]
  ring

private theorem image_order (φ : Isogeny W.toAffine V.toAffine) (hs : Sep φ)
    (hd : φ.degree = 2) (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    addOrderOf (φ.toPointHom T) = 11 := by
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, ← ht, addOrderOf_nsmul_eq_zero, map_zero]
  · apply (show Nat.Coprime 11 2 by decide).dvd_of_dvd_mul_right
    rw [← ht, addOrderOf_dvd_iff_nsmul_eq_zero, ← hd, mul_smul, ← pointMap_dual_pointMap φ T,
      Hom.pointMap_ofIsogeny_eq_toPointHom φ, ← Hom.pointMap_nsmul, addOrderOf_nsmul_eq_zero,
      Hom.pointMap_zero]

private theorem velu_order (φ : Isogeny W.toAffine V.toAffine) (hs : Sep φ)
    (hd : φ.degree = 2) (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    addOrderOf ((veluIsogeny W.toAffine φ.ker).toPointHom T) = 11 := by
  apply image_order (veluIsogeny W.toAffine φ.ker) (by infer_instance) _ T ht
  rw [degree_veluIsogeny, φ.card_ker_eq_degree, hd]

private theorem velu_step (h2 : (2 : K) ≠ 0) (φ : Isogeny W.toAffine V.toAffine)
    (hd : φ.degree = 2) (H : W.toAffine.Point) (hH : H ≠ 0) (hk : φ.toPointHom H = 0)
    (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    mark ((veluIsogeny W.toAffine φ.ker).toPointHom T) = stepPair (mark T) (ratio T H.xCoord) := by
  have hs := degree_two_sep h2 φ hd
  have hh := kernel_double h2 φ hd H hk
  have ht' := image_order φ hs hd T ht
  let U := (veluIsogeny W.toAffine φ.ker).toPointHom T
  let D := (2 • T).xCoord - T.xCoord
  let v := veluX (gap T 3) (gap T 4) (ratio T H.xCoord)
  have him (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 5) :
      (j • U).xCoord = T.xCoord + D * v (gap T j) := by
    have hp : φ.toPointHom (j • T) ≠ 0 := by
      rw [map_nsmul]
      exact nsmul_ne _ ht' hj hj'
    have hne : j • T ≠ H := fun h ↦ hp (h ▸ hk)
    unfold U
    rw [← map_nsmul, sum_two φ hs hd H hH hk _ hp,
      shifted_translation h2 H hH hh _ (nsmul_ne T ht hj hj') hne]
    exact normalize_image h2 T ht _ H.xCoord
  have h1 := him 1 le_rfl (by decide)
  have h2' := him 2 (by decide) (by decide)
  rw [one_smul, gap_one] at h1
  rw [gap_two T ht] at h2'
  have hg (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 5) :
      gap U j = stepCoord (gap T 3) (gap T 4) (ratio T H.xCoord) (gap T j) := by
    change ((j • U).xCoord - U.xCoord) / ((2 • U).xCoord - U.xCoord) = _
    rw [him j hj hj', h1, h2', add_sub_add_left_eq_sub, add_sub_add_left_eq_sub,
      ← mul_sub, ← mul_sub, mul_div_mul_left _ _ (show D ≠ 0 from gap_denom_ne T ht)]
    rfl
  exact Prod.ext (hg 3 (by decide) (by decide)) (hg 4 (by decide) (by decide))

/-- A degree-two quotient with the given kernel induces the explicitly
normalized step on both coordinates of the marking. -/
theorem mark_step (h2 : (2 : K) ≠ 0) (φ : Isogeny W.toAffine V.toAffine)
    (hd : φ.degree = 2) (H : W.toAffine.Point) (hH : H ≠ 0) (hk : φ.toPointHom H = 0)
    (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    poly (gap T 3) (gap T 4) (ratio T H.xCoord) = 0 ∧
    mark (φ.toPointHom T) = stepPair (mark T) (ratio T H.xCoord) := by
  refine ⟨poly_of_double h2 H hH (kernel_double h2 φ hd H hk) T ht, ?_⟩
  have hs := degree_two_sep h2 φ hd
  obtain ⟨e, he, -⟩ := (existsUnique_comp_veluIsogeny_eq_iff_le_ker W.toAffine φ.ker φ).mpr le_rfl
  have hd' : e.degree = 1 := by
    have h := congrArg Isogeny.degree he
    rw [degree_comp, degree_veluIsogeny, φ.card_ker_eq_degree, hd] at h
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (h.trans (one_mul 2).symm)
  have hv := mark_iso_pointMap e hd' _ (velu_order φ hs hd T ht)
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom (veluIsogeny W.toAffine φ.ker),
    ← Hom.comp_pointMap, Hom.ofIsogeny_comp_ofIsogeny, he,
    Hom.pointMap_ofIsogeny_eq_toPointHom φ,
    Hom.pointMap_ofIsogeny_eq_toPointHom (veluIsogeny W.toAffine φ.ker)] at hv
  exact hv.trans (velu_step h2 φ hd H hH hk T ht)

/-- The same step using the point map of the associated homomorphism. -/
theorem mark_step_hom (h2 : (2 : K) ≠ 0) (φ : Isogeny W.toAffine V.toAffine)
    (hd : φ.degree = 2) (H : W.toAffine.Point) (hH : H ≠ 0)
    (hk : (Hom.ofIsogeny φ).pointMap H = 0) (T : W.toAffine.Point) (ht : addOrderOf T = 11) :
    poly (gap T 3) (gap T 4) (ratio T H.xCoord) = 0 ∧
    mark ((Hom.ofIsogeny φ).pointMap T) = stepPair (mark T) (ratio T H.xCoord) := by
  have hs := degree_two_sep h2 φ hd
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom φ] at hk ⊢
  exact mark_step h2 φ hd H hH hk T ht

#print axioms poly_of_double
#print axioms mark_step
#print axioms mark_step_hom

end PrimeTwists.Marked11
