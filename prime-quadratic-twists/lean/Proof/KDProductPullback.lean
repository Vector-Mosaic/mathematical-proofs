import KDProductDivisor
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.DivisorPullback
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Place
import TauCeti.FieldTheory.FunctionField.Divisor.Automorphism

/-!
# The kernel product as an identity of rational functions

Translation by T sends the divisor of a vertical line to the divisor shifted
by −T. Summing over the kernel is therefore the pullback of the vertical
divisor on the target, with no restriction on the order of the point.
-/

noncomputable section
namespace PrimeTwists.Descent.KernelProduct

open TauCeti AlgebraicGeometry WeierstrassCurve WeierstrassCurve.Affine
open IsDedekindDomain

variable {k : Type} [Field k] {W : WeierstrassCurve.Affine k} [W.IsElliptic]

variable [DecidableEq k]

def translated (U T : W.Point) : W.FunctionFieldˣ :=
  Units.map (W.translation (Point.equivBaseChangeSelf W T) :
    W.FunctionField →* W.FunctionField) (vertical U)

private theorem principal_product {U : W.Point} (hU : U ≠ 0) (s : Finset W.Point) :
    Divisor.principal W.isFunctionField (∏ T ∈ s, translated U T) =
      ∑ T ∈ s, ((atom (U - T) - atom (-T)) + (atom (-U - T) - atom (-T))) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, Divisor.principal_one]
  | @insert T s hT ih =>
    rw [Finset.prod_insert hT, Finset.sum_insert hT, Divisor.principal_mul, ih,
      translated, Divisor.principal_smul, principal_vertical hU]
    simp only [atom, smul_add, smul_sub, WeilDivisor.smul_ofPoint,
      translation_smul_pointEquivDegreeOnePlace, zero_sub]

variable [IsAlgClosed k] [CharZero k] {V : WeierstrassCurve.Affine k} [V.IsElliptic]

theorem function_product (φ : Isogeny W V) (U : W.Point) (hU : φ.toPointHom U ≠ 0) :
    ∃ c : kˣ, (∏ T ∈ (φ.finite_setOf_toPointHom_eq 0).toFinset,
      (translated U T : W.FunctionField)) =
      algebraMap k W.FunctionField (c : k) * φ.fieldPullback (vertical (φ.toPointHom U)) := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let G := (φ.finite_setOf_toPointHom_eq 0).toFinset
  have hg (T : W.Point) (h : T ∈ G) : -T ∈ G := by
    simp only [G, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
    rw [map_neg, h, neg_zero]
  have hdiv : Divisor.principal W.isFunctionField (∏ T ∈ G, translated U T) =
      Divisor.principal W.isFunctionField (Units.map
        (algebraMap V.FunctionField W.FunctionField : _ →* _)
        (vertical (φ.toPointHom U))) := by
    have hn : U ≠ 0 := fun h ↦ hU (h ▸ map_zero _)
    rw [principal_product hn, ← φ.divisorPullback_principal (fun _ ↦ rfl),
      principal_vertical hU, map_add]
    unfold atom
    rw [φ.divisorPullback_ofPoint_sub_eq_sum (P₀ := U) rfl,
      φ.divisorPullback_ofPoint_sub_eq_sum (map_neg φ.toPointHom U),
      ← Finset.sum_add_distrib]
    refine Finset.sum_nbij' (fun T ↦ -T) (fun T ↦ -T) hg hg
      (fun T _ ↦ neg_neg T) (fun T _ ↦ neg_neg T) (fun T _ ↦ ?_)
    simp only [sub_eq_add_neg]
  obtain ⟨c,hc⟩ := Divisor.exists_units_algebraMap_mul_of_principal_eq _
    (isIntegrallyClosedIn_functionField W) hdiv
  rw [Units.coe_prod] at hc
  exact ⟨c,hc⟩

end PrimeTwists.Descent.KernelProduct
