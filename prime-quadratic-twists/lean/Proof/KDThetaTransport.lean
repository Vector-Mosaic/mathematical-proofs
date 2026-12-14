import KDTheta
import ECFamilyMap
import ECVeluRed
import PrimeTwists.Quadratic

/-!
# Transport of the CM generator by isogenies in characteristic zero

A nonzero homomorphism has nonzero pullback on the invariant differential
in characteristic zero. This permits comparison of the two composites
after Galois transport using the embedded CM type alone.
-/
noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}
  (D : Family Tate.K F (cmType τ))
open WeierstrassCurve.Affine

section
variable {K : Type} [Field K] [CharZero K]
  {W V : WeierstrassCurve K} [W.IsElliptic] [V.IsElliptic]

private theorem hom_eq_of_pullback {a b : Hom W.toAffine V.toAffine}
    (h : a.pullbackDifferential (invariantDifferential V.toAffine) =
      b.pullbackDifferential (invariantDifferential V.toAffine)) : a = b := by
  apply sub_eq_zero.mp
  rcases (a-b).eq_zero_or_exists_ofIsogeny with hz | ⟨e,he⟩
  · exact hz
  exfalso
  apply (isSeparable_iff_pullbackDifferential_ne_zero e).mp (sep_zero e)
  rw [← Hom.pullbackDifferential_ofIsogeny, ← he,
    Hom.pullbackDifferential_sub_invariantDifferential, h, sub_self]

/-- Every homomorphism of curves intertwines endomorphisms acting on
the tangent lines by the same scalar. -/
theorem hom_intertwines_of_tangent (φ : Hom W.toAffine V.toAffine)
    {a : Endo W} {b : Endo V} (h : tangent W a = tangent V b) :
    φ.comp a = b.comp φ := by
  apply hom_eq_of_pullback
  obtain ⟨x,hx⟩ := φ.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.exists
  rw [Hom.pullbackDifferential_comp, Hom.pullbackDifferential_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, tangent_spec V, map_smul, hx, map_smul, tangent_spec W, h,
    smul_comm]

end

/-- The image of θ under the transported CM type, for either sign. -/
theorem cmTheta_type (τ : F.K →ₐ[ℚ] Tate.K) (hs : SplitField n F)
    (κ : QuadraticAction (NumberField.discr F.K)) (g : GQ) :
    (κ.χ g = 1 → g (cmType τ F.theta) = cmType τ F.theta) ∧
    (κ.χ g = -1 → g (cmType τ F.theta) = 1 - cmType τ F.theta) := by
  have hx := congrArg (cmType τ) F.theta_relation
  rw [cmTheta_discr hs, map_pow, map_sub, map_mul, map_ofNat, map_one, map_intCast] at hx
  have hg := κ.law_of_square g hx
  rw [map_sub, map_mul, map_ofNat, map_one] at hg
  constructor
  · intro h
    rw [h, Units.val_one, Int.cast_one, one_mul] at hg
    apply mul_left_cancel₀ (show (2 : Tate.K) ≠ 0 by norm_num)
    linear_combination hg
  · intro h
    rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hg
    apply mul_left_cancel₀ (show (2 : Tate.K) ≠ 0 by norm_num)
    linear_combination hg

/-- Transport of θ on every geometric point, without a condition on
the degree of the chosen isogeny. -/
theorem cmTheta_transport (hs : SplitField n F) (κ : QuadraticAction (NumberField.discr F.K))
    (g : GQ) (e : Isogeny ((D.W 1).map g.toRingHom).toAffine (D.W 1).toAffine)
    (P : (D.W 1).toAffine.Point) :
    (κ.χ g = 1 →
      e.toPointHom (((D.action 1 F.theta).pointMap P).mapAlong g.toRingHom g.toRingHom.injective) =
        (D.action 1 F.theta).pointMap (e.toPointHom (P.mapAlong g.toRingHom g.toRingHom.injective))) ∧
    (κ.χ g = -1 →
      e.toPointHom (((D.action 1 F.theta).pointMap P).mapAlong g.toRingHom g.toRingHom.injective) =
        e.toPointHom (P.mapAlong g.toRingHom g.toRingHom.injective) -
          (D.action 1 F.theta).pointMap (e.toPointHom (P.mapAlong g.toRingHom g.toRingHom.injective))) := by
  have : Algebra.IsSeparable e.fieldPullback.fieldRange
      ((D.W 1).map g.toRingHom).toAffine.FunctionField := sep_zero e
  have ht : tangent (D.W 1) (D.action 1 F.theta) = cmType τ F.theta :=
    DFunLike.congr_fun (D.type 1) F.theta
  have step (b : Endo (D.W 1)) (hb : g (cmType τ F.theta) = tangent (D.W 1) b) :
      e.toPointHom (((D.action 1 F.theta).pointMap P).mapAlong g.toRingHom g.toRingHom.injective) =
        b.pointMap (e.toPointHom (P.mapAlong g.toRingHom g.toRingHom.injective)) := by
    have ha : tangent ((D.W 1).map g.toRingHom) ((D.action 1 F.theta).map g.toRingHom) =
        tangent (D.W 1) b := by
      rw [Family.tangent_map, ht]
      exact hb
    have he := hom_intertwines_of_tangent (Hom.ofIsogeny e) ha
    have hx := congrArg (fun f => Hom.pointMap f (P.mapAlong g.toRingHom g.toRingHom.injective)) he
    simp only [Hom.comp_pointMap, Hom.pointMap_map, Hom.pointMap_ofIsogeny_eq_toPointHom] at hx
    exact hx
  constructor
  · intro h
    exact step _ (((cmTheta_type τ hs κ g).1 h).trans ht.symm)
  · intro h
    have hb : g (cmType τ F.theta) = tangent (D.W 1) (1 - D.action 1 F.theta) := by
      rw [map_sub, map_one, ht]
      exact (cmTheta_type τ hs κ g).2 h
    rw [step _ hb, Hom.sub_pointMap, Hom.one_def, Hom.id_pointMap]

#print axioms hom_intertwines_of_tangent
#print axioms cmTheta_type
#print axioms cmTheta_transport
end PrimeTwists.Descent
