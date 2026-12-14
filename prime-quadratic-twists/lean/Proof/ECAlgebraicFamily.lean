import ECFamilyDescent
import ECFamilyJ
import ECBoundedJ
import ECPeriodFamily
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Algebraic models of the complex CM family

The valuation bound makes each complex j-invariant algebraic over ℚ.
A model with that invariant gives an isomorphism over ℂ, and fullness
descends the CM actions and ideal inclusions along the fixed embedding.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Specialize
open Canonical Complex TauCeti Isogeny WeierstrassCurve
open scoped Classical NumberField WeierstrassCurve

/-- The embedding used for the complex lattices of the specified CM type. -/
def complexType {F : Domain} (τ : F.K →ₐ[ℚ] Tate.K) : F.K →ₐ[ℚ] ℂ :=
  Tate.embedding.toRatAlgHom.comp τ

private theorem lift_j (j : ℂ) (hj : IsAlgebraic ℚ j) : ∃ x, Tate.embedding x = j := by
  let _ : Algebra Tate.K ℂ := Tate.embedding.toAlgebra
  have hj' : IsIntegral Tate.K j := hj.isIntegral.tower_top
  obtain ⟨x,hx⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := Tate.K) (K := integralClosure Tate.K ℂ)).surjective ⟨j,hj'⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- The family over the algebraic closure with its chosen complex uniformizations. -/
theorem algebraic_family {F : Domain} {n : ℕ} (hs : SplitField n F)
    (τ : F.K →ₐ[ℚ] Tate.K) (A : F.Pic → F.A) (hc : ∀ i, ClassGroup.mk0 (A i) = i)
    (L : F.Pic → PeriodPair) (hL : ∀ i, Presents (complexType (F := F) τ) (A i) (L i)) :
    ∃ D : Family Tate.K F (cmType τ), ∀ i, ∃ φ : Isogeny (L i).ellipticLatticeModel.toAffine
      ((D.base Tate.embedding).W i).toAffine, φ.degree = 1 ∧
        Intertwines (F := F) (periodAction (hL i)) ((D.base Tate.embedding).action i) φ := by
  let C : Family ℂ F (Tate.embedding.comp (cmType τ)) := periods (complexType (F := F) τ) A hc L hL
  have halg (i : F.Pic) : IsAlgebraic ℚ (C.W i).j :=
    algebraic_j _ fun _ _ v h2 => C.bounded_j hs v h2 i
  choose x hx using fun i => lift_j _ (halg i)
  let W (i : F.Pic) := ofJ (x i)
  have hW (i : F.Pic) : (C.W i).j = ((W i).map Tate.embedding).j := by
    unfold W
    rw [map_j, ofJ_j, hx]
  choose u hu using fun i => exists_variableChange_of_j_eq _ _ (hW i)
  exact Family.descend Tate.embedding C W
    (fun i => variableChangeIsogeny (u i) (hu i)) (fun i => degree_variableChangeIsogeny _ _)

#print axioms algebraic_family
end PrimeTwists.Elliptic.Specialize
