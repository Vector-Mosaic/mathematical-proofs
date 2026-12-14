import ECTwoFormula
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

/-!
# Marked abscissas under a degree-two isogeny

At the nonzero kernel point P, translation by P acts by inversion on
the shifted abscissa. A half R of P is sent to its negative by this
translation, so its shifted abscissa r satisfies r² = b. Completing the
square then identifies the isogeny with the explicit quotient up to a
single change of variables on the target.
-/

noncomputable section
namespace PrimeTwists.Congruent
open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open Elliptic.Specialize
open scoped Classical WeierstrassCurve

variable {W V U : WeierstrassCurve ℂ} [W.IsElliptic] [V.IsElliptic] [U.IsElliptic]

omit [W.IsElliptic] in
private theorem shifted_ne {P T : W.toAffine.Point}
    (hP : P ≠ 0) (hn : -P = P) (hT : T ≠ 0) (hne : T ≠ P) :
    T.xCoord - P.xCoord ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  exact hne ((Point.eq_or_eq_neg_of_xCoord_eq hT hP he).elim id (fun h => h.trans hn))

omit [W.IsElliptic] in
private theorem half_value {P R : W.toAffine.Point}
    (hP : P ≠ 0) (hn : -P = P) (hR : (2 : ℕ) • R = P) :
    R ≠ 0 ∧ R ≠ P ∧ R.xCoord - P.xCoord ≠ 0 ∧
    3 * P.xCoord ^ 2 + W.b₂ * P.xCoord / 2 + W.b₄ / 2 = (R.xCoord - P.xCoord)^2 := by
  have hPP := neg_eq_iff_add_eq_zero.mp hn
  have h₀ : R ≠ 0 := fun h => hP (by rw [← hR, h, two_nsmul, zero_add])
  have h₁ : R ≠ P := fun h => hP (by rw [← hR, h, two_nsmul, hPP])
  have hr := shifted_ne hP hn h₀ h₁
  refine ⟨h₀, h₁, hr, ?_⟩
  have hRP : R + P = -R := by
    rw [eq_neg_iff_add_eq_zero, add_right_comm, ← two_nsmul, hR, hPP]
  have hψ := (Point.some_add_self_eq_zero_iff (Point.nonsingular_coords hP)).mp
    (by rw [Point.some_coords hP, hPP])
  have hx := Point.xCoord_add_sub_mul_sub (Point.nonsingular_coords hP) hψ
    (Point.nonsingular_coords h₀) (sub_ne_zero.mp hr)
  rw [Point.some_coords h₀, Point.some_coords hP, hRP, Point.xCoord_neg, evalEval_polynomialX] at hx
  rw [evalEval_polynomialY] at hψ
  rw [b₂, b₄]
  linear_combination W.a₁ / 2 * hψ - hx

private theorem eval_comp (g : Isogeny V.toAffine U.toAffine)
    (f : Isogeny W.toAffine V.toAffine) (T : W.toAffine.Point) :
    (g.comp f).toPointHom T = g.toPointHom (f.toPointHom T) := by
  have hf := sep_zero_char f
  have hg := sep_zero_char g
  have hgf := sep_zero_char (g.comp f)
  rw [← Hom.pointMap_ofIsogeny_eq_toPointHom, ← Hom.ofIsogeny_comp_ofIsogeny,
    Hom.comp_pointMap, Hom.pointMap_ofIsogeny_eq_toPointHom,
    Hom.pointMap_ofIsogeny_eq_toPointHom]

private theorem change_injective (C : VariableChange ℂ) (hc : C • W = V) :
    Function.Injective (variableChangeIsogeny C hc).toPointHom := by
  have hi : C⁻¹ • V = W := by rw [← hc, inv_smul_smul]
  refine Function.LeftInverse.injective (g := (variableChangeIsogeny C⁻¹ hi).toPointHom) ?_
  intro T
  rw [← eval_comp, variableChangeIsogeny_inv_comp, toPointHom_id]
  rfl

private theorem target_chart (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (P : W.toAffine.Point) (hP : P ≠ 0) (hk : φ.toPointHom P = 0) (hn : -P = P)
    (a b : ℂ) (hD : (⟨1, P.xCoord, -W.a₁ / 2, P.yCoord⟩ : VariableChange ℂ) • W = twoModel a b) :
    ∃ C : VariableChange ℂ, C • V = twoModel (-2*a) (a^2 - 4*b) ∧
      ∀ T : W.toAffine.Point, T ≠ 0 → T ≠ P →
        (φ.toPointHom T).xCoord =
          (C.u : ℂ)^2 * IsogenyTwo.X a b (T.xCoord - P.xCoord) + C.r := by
  let D : VariableChange ℂ := ⟨1, P.xCoord, -W.a₁ / 2, P.yCoord⟩
  have : (twoModel a b).IsElliptic := by rw [← hD]; infer_instance
  have hδ := (twoModel a b).isUnit_Δ.ne_zero
  rw [two_discriminant] at hδ
  have hb : b ≠ 0 := fun e => hδ (by rw [e]; ring)
  have hD' : a^2 - 4*b ≠ 0 := fun e => hδ (by rw [e, mul_zero])
  have : (twoModel (-2*a) (a^2 - 4*b)).IsElliptic := by
    rw [isElliptic_iff, two_discriminant, show (-2*a)^2 - 4*(a^2 - 4*b) = 16*b by ring]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hD'))
      (mul_ne_zero (by norm_num) hb))
  let d := variableChangeIsogeny D hD
  let ψ := Hom.toIsogeny (IsogenyTwo.quotient_ne_zero (two_coeff a b) (two_coeff _ _))
  have h₀ : (twoModel a b).toAffine.Nonsingular 0 0 := by
    rw [← equation_iff_nonsingular, (two_coeff a b).equation_iff]
    ring
  have ho : d.toPointHom P = .some 0 0 h₀ := by
    apply (changed_iff D hD P hP _ (Point.some_ne_zero _)).mp
    simp [Changed, D]
  have hi : Function.Injective d.toPointHom := change_injective D hD
  have hφ := sep_zero_char φ
  have hψ := sep_zero_char ψ
  have hq := sep_zero_char (ψ.comp d)
  have he' : φ.toPointHom.ker = (ψ.comp d).toPointHom.ker := by
    apply AddSubgroup.ext
    intro T
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, kernel_two φ hd P hP hk, eval_comp,
      ← Hom.pointMap_ofIsogeny_eq_toPointHom]
    unfold ψ
    rw [Hom.ofIsogeny_toIsogeny, explicit_kernel hb (two_coeff a b) (two_coeff _ _) h₀,
      ← ho, ← map_zero d.toPointHom, hi.eq_iff, hi.eq_iff]
  have he : φ.ker = (ψ.comp d).ker := by
    rw [ker_eq_map_ker_toPointHom, ker_eq_map_ker_toPointHom, he']
  obtain ⟨C, ⟨hc,heq⟩, _⟩ := existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq
    φ.card_ker_eq_degree (ψ.comp d).card_ker_eq_degree he
  refine ⟨C, hc, ?_⟩
  intro T hT hne
  have hdT : d.toPointHom T ≠ 0 := by rw [← map_zero d.toPointHom]; exact hi.ne hT
  have hs := ((changed_iff D hD T hT _ hdT).mpr rfl).1
  have hx : (d.toPointHom T).xCoord = T.xCoord - P.xCoord := by
    simp only [D, Units.val_one, one_pow, one_mul] at hs
    exact eq_sub_iff_add_eq.mpr hs.symm
  have hx' : (d.toPointHom T).xCoord ≠ 0 := hx.trans_ne (shifted_ne hP hn hT hne)
  have heval := IsogenyTwo.quotient_some (two_coeff a b) (two_coeff _ _)
    (Point.nonsingular_coords hdT) hx'
  rw [Hom.pointMapHom_apply, Point.some_coords hdT] at heval
  have him : (variableChangeIsogeny C hc).toPointHom (φ.toPointHom T) =
      .some _ _ (IsogenyTwo.nonsingular_XY (two_coeff a b) (two_coeff _ _)
        (Point.nonsingular_coords hdT).1 hx') := by
    rw [← eval_comp, heq, eval_comp, ← Hom.pointMap_ofIsogeny_eq_toPointHom]
    unfold ψ
    rw [Hom.ofIsogeny_toIsogeny, heval]
  have hφT : φ.toPointHom T ≠ 0 := by
    rw [Ne, kernel_two φ hd P hP hk]
    exact not_or.mpr ⟨hT,hne⟩
  have ht := ((changed_iff C hc _ hφT _ (Point.some_ne_zero _)).mpr him).1
  rw [Point.xCoord_some, hx] at ht
  exact ht

omit [V.IsElliptic] in
private theorem chart_coeff (C : VariableChange ℂ) (a r x : ℂ)
    (hc : C • V = twoModel (-2*a) (a^2 - 4*r^2))
    (hx : x = (C.u : ℂ)^2 * (a + 2*r) + C.r) :
    3*x + V.b₂/4 = (C.u : ℂ)^2 * (a + 6*r) ∧
      3*x^2 + V.b₂*x/2 + V.b₄/2 = ((C.u : ℂ)^2)^2 * 4*r*(a + 2*r) := by
  have h₂ : V.b₂ + 12*C.r = (C.u : ℂ)^2 * (-8*a) := by
    have h : (C • V).b₂ = -8*a := by rw [hc]; simp only [twoModel, b₂]; ring
    rw [← h, variableChange_b₂, Units.val_inv_eq_inv_val]
    field_simp
  have h₄ : V.b₄ + C.r * V.b₂ + 6 * C.r^2 = (C.u : ℂ)^4 * (2*(a^2 - 4*r^2)) := by
    have h : (C • V).b₄ = 2*(a^2 - 4*r^2) := by rw [hc]; simp only [twoModel, b₄]; ring
    rw [← h, variableChange_b₄, Units.val_inv_eq_inv_val]
    field_simp
  rw [hx]
  constructor
  · linear_combination h₂ / 4
  · linear_combination h₄ / 2 + (C.u : ℂ)^2 * (a + 2*r) / 2 * h₂

/-- The shifted abscissa of a half of the kernel point fixes the next
marked coefficients and the gaps of all other images, up to one scale. -/
theorem two_gaps (φ : Isogeny W.toAffine V.toAffine) (hd : φ.degree = 2)
    (P R : W.toAffine.Point) (hP : P ≠ 0) (hk : φ.toPointHom P = 0)
    (hR : (2 : ℕ) • R = P) :
    let r := R.xCoord - P.xCoord
    let a := 3 * P.xCoord + W.b₂ / 4
    let b := 3 * P.xCoord^2 + W.b₂ * P.xCoord / 2 + W.b₄ / 2
    let P' := φ.toPointHom R
    r ≠ 0 ∧ b = r^2 ∧ ∃ c : ℂ, c ≠ 0 ∧
      3 * P'.xCoord + V.b₂ / 4 = c * (a + 6*r) ∧
      3 * P'.xCoord^2 + V.b₂ * P'.xCoord / 2 + V.b₄ / 2 = c^2 * 4*r*(a + 2*r) ∧
      ∀ T : W.toAffine.Point, T ≠ 0 → T ≠ P →
        (φ.toPointHom T).xCoord - P'.xCoord =
          c * ((T.xCoord - P.xCoord) - r)^2 / (T.xCoord - P.xCoord) := by
  intro r a b P'
  have hn : -P = P :=
    ((kernel_two φ hd P hP hk (-P)).mp (by rw [map_neg, hk, neg_zero])).resolve_left
      (neg_ne_zero.mpr hP)
  obtain ⟨h₀, h₁, hr, hb⟩ := half_value hP hn hR
  obtain ⟨C, hc, hq⟩ := target_chart φ hd P hP hk hn a b (normalized_two P hP hn)
  change b = r^2 at hb
  change r ≠ 0 at hr
  rw [hb] at hc hq
  have hx : P'.xCoord = (C.u : ℂ)^2 * (a + 2*r) + C.r := by
    have hX : IsogenyTwo.X a (r^2) r = a + 2*r := by
      rw [IsogenyTwo.X]
      field_simp
      ring
    exact (hq R h₀ h₁).trans (by rw [hX])
  obtain ⟨h₂,h₄⟩ := chart_coeff C a r _ hc hx
  refine ⟨hr, hb, (C.u : ℂ)^2, pow_ne_zero _ C.u.ne_zero, h₂, h₄, ?_⟩
  intro T hT hne
  have ht := shifted_ne hP hn hT hne
  rw [hq T hT hne, hx, IsogenyTwo.X]
  field_simp
  ring

#print axioms two_gaps

end PrimeTwists.Congruent
