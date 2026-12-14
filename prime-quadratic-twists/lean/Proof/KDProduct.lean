import KDProductPullback
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap

/-!
# A product identity for isogenies on affine points

Evaluation in a place is multiplicative even when one of the factors
vanishes. Thus the rational function identity specializes at every
point off the kernel, including the fibres of the two zeros.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti WeierstrassCurve WeierstrassCurve.Affine

namespace KernelProduct

variable {k L : Type} [Field k] [Field L] [Algebra k L]

private def Evaluates (v : Place k L) (f : L) (x : k) : Prop :=
  v.valuation (f - algebraMap k L x) < 1

private theorem eval_mul {v : Place k L} {f g : L} {x y : k}
    (hf : Evaluates v f x) (hg : Evaluates v g y) :
    Evaluates v (f * g) (x * y) := by
  unfold Evaluates at *
  have h₁ := Valuation.IsTrivialOn.valuation_algebraMap_le_one v.valuation x
  have h₂ : v.valuation g ≤ 1 := by
    simpa only [sub_add_cancel] using
      v.valuation.map_add_le hg.le (Valuation.IsTrivialOn.valuation_algebraMap_le_one v.valuation y)
  rw [map_mul, show f * g - algebraMap k L x * algebraMap k L y =
    (f - algebraMap k L x) * g + algebraMap k L x * (g - algebraMap k L y) by ring]
  apply v.valuation.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ zero_le) (by rwa [mul_one])
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ zero_le) (by rwa [one_mul])

private theorem eval_prod {v : Place k L} {ι : Type} (s : Finset ι)
    (f : ι → L) (x : ι → k) (h : ∀ i ∈ s, Evaluates v (f i) (x i)) :
    Evaluates v (∏ i ∈ s, f i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Evaluates]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact eval_mul (h i (Finset.mem_insert_self ..)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

variable [DecidableEq k] {W : WeierstrassCurve.Affine k} [W.IsElliptic]

omit [DecidableEq k] in
private theorem eval_vertical (U P : W.Point) (hP : P ≠ 0) :
    Evaluates (W.pointEquivDegreeOnePlace P).1 (vertical U) (P.xCoord - U.xCoord) := by
  unfold Evaluates
  rw [vertical_val, map_sub (algebraMap k W.FunctionField), sub_sub_sub_cancel_right]
  rcases P with _ | ⟨x, y, h⟩
  · exact (hP rfl).elim
  rw [coe_pointEquivDegreeOnePlace_some, Point.xCoord_some]
  exact valuation_pointPlace_genericX_sub_lt_one W h.1

private theorem eval_translated (U P T : W.Point) (h : P + T ≠ 0) :
    Evaluates (W.pointEquivDegreeOnePlace P).1 (translated U T) ((P + T).xCoord - U.xCoord) := by
  let σ := W.translation (Point.equivBaseChangeSelf W T)
  have hv : σ • (W.pointEquivDegreeOnePlace (P + T)).1 = (W.pointEquivDegreeOnePlace P).1 := by
    unfold σ
    rw [translation_smul_pointEquivDegreeOnePlace, add_sub_cancel_right]
  change (W.pointEquivDegreeOnePlace P).1.valuation
    (σ (vertical U) - algebraMap k W.FunctionField ((P + T).xCoord - U.xCoord)) < 1
  rw [← σ.commutes, ← map_sub, ← hv, Place.valuation_smul_apply]
  exact eval_vertical U (P + T) h

variable [IsAlgClosed k] [CharZero k] {V : WeierstrassCurve.Affine k} [V.IsElliptic]

private theorem eval_pullback (φ : Isogeny W V) (U P : W.Point) (hP : φ.toPointHom P ≠ 0) :
    Evaluates (W.pointEquivDegreeOnePlace P).1
      (φ.fieldPullback (vertical (φ.toPointHom U)))
      ((φ.toPointHom P).xCoord - (φ.toPointHom U).xCoord) := by
  unfold Evaluates
  rw [← φ.fieldPullback.commutes, ← map_sub]
  have h := eval_vertical (φ.toPointHom U) (φ.toPointHom P) hP
  cases he : φ.toPointHom P with
  | zero => exact (hP he).elim
  | some x y hxy =>
    rw [he] at h
    unfold Evaluates at h
    rw [coe_pointEquivDegreeOnePlace_some] at h
    exact φ.valuation_fieldPullback_lt_one_of_toPointHom_eq_some he h

end KernelProduct

open KernelProduct

variable {k : Type} [Field k] [DecidableEq k] [IsAlgClosed k] [CharZero k]
  {W V : WeierstrassCurve k} [W.IsElliptic] [V.IsElliptic]

/-- The product over the geometric kernel of a translated vertical line
is a nonzero constant times the vertical line on the target, pulled back along the isogeny. -/
theorem kernel_product (φ : Isogeny W.toAffine V.toAffine) (U : W.toAffine.Point)
    (hU : φ.toPointHom U ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ P : W.toAffine.Point, φ.toPointHom P ≠ 0 →
      ∏ T ∈ (φ.finite_setOf_toPointHom_eq 0).toFinset, ((P + T).xCoord - U.xCoord) =
        c * ((φ.toPointHom P).xCoord - (φ.toPointHom U).xCoord) := by
  obtain ⟨c, hc⟩ := function_product φ U hU
  refine ⟨c, c.ne_zero, fun P hP ↦ ?_⟩
  let v := (W.toAffine.pointEquivDegreeOnePlace P).1
  have he : Evaluates v (algebraMap k W.toAffine.FunctionField (c : k)) (c : k) := by
    simp [Evaluates]
  have h := eval_mul he (eval_pullback φ U P hP)
  rw [← hc] at h
  refine v.eq_of_valuation_sub_lt_one ?_ h
  refine eval_prod (φ.finite_setOf_toPointHom_eq 0).toFinset
    (fun T ↦ (translated U T : W.toAffine.FunctionField))
    (fun T ↦ (P + T).xCoord - U.xCoord) (fun T hT ↦ eval_translated U P T ?_)
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hT
  intro hz
  apply hP
  simpa only [map_add, hT, add_zero, map_zero] using congrArg φ.toPointHom hz

#print axioms kernel_product

/-- The same identity for a prescribed finite kernel and the geometric point map. -/
theorem kernel_product_pointMap (φ : Isogeny W.toAffine V.toAffine)
    (G : Finset W.toAffine.Point)
    (hG : ∀ T, T ∈ G ↔ (Isogeny.Hom.ofIsogeny φ).pointMap T = 0)
    (U : W.toAffine.Point) (hU : U ∉ G) :
    ∃ c : k, c ≠ 0 ∧ ∀ P : W.toAffine.Point, P ∉ G →
      ∏ T ∈ G, ((P + T).xCoord - U.xCoord) =
        c * (((Isogeny.Hom.ofIsogeny φ).pointMap P).xCoord -
          ((Isogeny.Hom.ofIsogeny φ).pointMap U).xCoord) := by
  simp only [Isogeny.Hom.pointMap_ofIsogeny_eq_toPointHom] at hG ⊢
  have he : G = (φ.finite_setOf_toPointHom_eq 0).toFinset := by
    ext T
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hG]
  obtain ⟨c, hc, H⟩ := kernel_product φ U (mt (hG U).mpr hU)
  refine ⟨c, hc, fun P hP ↦ ?_⟩
  rw [he]
  exact H P (mt (hG P).mpr hP)

#print axioms kernel_product_pointMap

end PrimeTwists.Descent
