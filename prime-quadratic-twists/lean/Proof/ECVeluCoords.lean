import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Velu.Isogeny
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place

/-!
# Evaluating Vélu's isogeny off its kernel

Translation carries the place of P + Q back to the place of P. This
identifies the value of each translated generic coordinate at P.
The pullback formula and uniqueness of residues determine both
coordinates of the quotient point.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open TauCeti Isogeny WeierstrassCurve.Affine
open scoped WeierstrassCurve
variable {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K] {W : WeierstrassCurve K} [W.IsElliptic]

omit [IsAlgClosed K] in
private theorem translated_value
    (Φ : AddSubgroup (W⁄K).toAffine.Point) [Fintype Φ]
    (P : W.toAffine.Point) (hP : P ∉ Φ)
    (f : W.toAffine.FunctionField) (g : W.toAffine.Point → K)
    (hg : ∀ R : W.toAffine.Point, R ≠ 0 →
      (pointEquivDegreeOnePlace W.toAffine R).1.valuation
        (f - algebraMap K W.toAffine.FunctionField (g R)) < 1) :
    (pointEquivDegreeOnePlace W.toAffine P).1.valuation
      ((∑ Q : Φ, (translation W.toAffine Q.val f - algebraMap K W.toAffine.FunctionField (g Q.val))) -
        algebraMap K W.toAffine.FunctionField (∑ Q : Φ, (g (P + (show W.toAffine.Point from Q.val)) - g Q.val))) < 1 := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun Q _ => ?_
  rw [map_sub (algebraMap K W.toAffine.FunctionField), sub_sub_sub_cancel_right]
  have hne : P + (show W.toAffine.Point from Q.val) ≠ 0 := by
    intro h
    apply hP
    rw [eq_neg_of_add_eq_zero_left h]
    exact Φ.neg_mem Q.property
  let σ := translation W.toAffine Q.val
  have hs : σ • (pointEquivDegreeOnePlace W.toAffine (P + (show W.toAffine.Point from Q.val))).1 =
      (pointEquivDegreeOnePlace W.toAffine P).1 := by
    let R : W.toAffine.Point := Q.val
    have H := translation_smul_pointEquivDegreeOnePlace W.toAffine R (P + R)
    rw [add_sub_cancel_right] at H
    exact H
  rw [← σ.commutes (g (P + (show W.toAffine.Point from Q.val))), ← map_sub σ, ← hs, Place.valuation_smul_apply]
  exact hg _ hne

/-- Coordinates of the image of any point outside the kernel of the Vélu quotient. -/
theorem velu_coords (Φ : AddSubgroup (W⁄K).toAffine.Point) [iΦ : Fintype Φ]
    (P : W.toAffine.Point) (hP : P ∉ Φ) :
    ((veluIsogeny W.toAffine Φ).toPointHom P).xCoord =
      ∑ Q : Φ, ((P + (show W.toAffine.Point from Q.val)).xCoord - Q.val.xCoord) ∧
    ((veluIsogeny W.toAffine Φ).toPointHom P).yCoord =
      ∑ Q : Φ, ((P + (show W.toAffine.Point from Q.val)).yCoord - Q.val.yCoord) := by
  have hne : (veluIsogeny W.toAffine Φ).toPointHom P ≠ 0 := by
    intro hφ
    have hh := ((veluIsogeny W.toAffine Φ).mem_ker_iff_toPointHom_eq_zero P).mpr hφ
    rw [ker_veluIsogeny] at hh
    exact hP hh
  obtain ⟨x, y, h, he⟩ : ∃ x y h, (veluIsogeny W.toAffine Φ).toPointHom P = .some x y h := by
    cases hφ : (veluIsogeny W.toAffine Φ).toPointHom P with
    | zero => exact (hne hφ).elim
    | some x y h => exact ⟨x, y, h, rfl⟩
  rw [he, Point.xCoord_some, Point.yCoord_some]
  constructor
  · have hx := (veluIsogeny W.toAffine Φ).valuation_fieldPullback_lt_one_of_toPointHom_eq_some
      he (valuation_pointPlace_genericX_sub_lt_one _ h.1)
    rw [map_sub, fieldPullback_veluIsogeny_genericX, AlgHom.commutes] at hx
    refine Place.eq_of_valuation_sub_lt_one _ hx ?_
    unfold veluX
    rw [Subsingleton.elim (Fintype.ofFinite Φ) iΦ]
    refine translated_value (W := W) Φ P hP (genericX W.toAffine) Point.xCoord ?_
    rintro (_ | ⟨a,b,h'⟩) hR
    · exact (hR rfl).elim
    · rw [coe_pointEquivDegreeOnePlace_some]
      exact valuation_pointPlace_genericX_sub_lt_one _ h'.1
  · have hy := (veluIsogeny W.toAffine Φ).valuation_fieldPullback_lt_one_of_toPointHom_eq_some
      he (valuation_pointPlace_genericY_sub_lt_one _ h.1)
    rw [map_sub, fieldPullback_veluIsogeny_genericY, AlgHom.commutes] at hy
    refine Place.eq_of_valuation_sub_lt_one _ hy ?_
    unfold veluY
    rw [Subsingleton.elim (Fintype.ofFinite Φ) iΦ]
    refine translated_value (W := W) Φ P hP (genericY W.toAffine) Point.yCoord ?_
    rintro (_ | ⟨a,b,h'⟩) hR
    · exact (hR rfl).elim
    · rw [coe_pointEquivDegreeOnePlace_some]
      exact valuation_pointPlace_genericY_sub_lt_one _ h'.1

/-- The formula with the subgroup given directly on the original point group.
The local binding presents the same subgroup in the base-change notation
used by the quotient map. -/
theorem velu_coords_self (Φ : AddSubgroup W.toAffine.Point) [iΦ : Fintype Φ]
    (P : W.toAffine.Point) (hP : P ∉ Φ) :
    let Ψ : AddSubgroup (W⁄K).toAffine.Point := Φ
    letI : Fintype Ψ := iΦ
    ((veluIsogeny W.toAffine Ψ).toPointHom P).xCoord =
      ∑ Q : Φ, ((P + Q.val).xCoord - Q.val.xCoord) ∧
    ((veluIsogeny W.toAffine Ψ).toPointHom P).yCoord =
      ∑ Q : Φ, ((P + Q.val).yCoord - Q.val.yCoord) := by
  let Ψ : AddSubgroup (W⁄K).toAffine.Point := Φ
  let _ : Fintype Ψ := iΦ
  exact velu_coords (W := W) Ψ P hP

#print axioms velu_coords_self
#print axioms velu_coords
end PrimeTwists.Elliptic.Specialize
