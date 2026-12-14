import ECReductions
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange

/-!
# Changing the field of a CM family

The action is transported pointwise on endomorphisms. The scalar on
the tangent space changes by the same embedding, since field change
commutes with pullback of the invariant differential. Ideal inclusions
and their factorizations are carried along with the family.
-/

noncomputable section
namespace PrimeTwists.Elliptic.Family

open TauCeti Isogeny WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve NumberField

variable {K L : Type} [Field K] [Field L] {F : Canonical.Domain} {ρ : 𝓞 F.K →+* K}
    (D : Family K F ρ) (f : K →+* L)

/-- The tangent scalar is functorial even at the zero endomorphism. -/
theorem tangent_map {W : WeierstrassCurve K} [W.IsElliptic] (x : Endo W) :
    tangent (W.map f) (x.map f) = f (tangent W x) := by
  rcases x.eq_zero_or_exists_ofIsogeny with rfl | ⟨φ, rfl⟩
  · rw [Hom.zero_map, map_zero, map_zero, map_zero]
  have hs := tangent_spec W (Hom.ofIsogeny φ)
  rw [Hom.pullbackDifferential_ofIsogeny] at hs
  apply smul_left_injective L (invariantDifferential_ne_zero (W.map f).toAffine)
  refine (tangent_spec (W.map f) ((Hom.ofIsogeny φ).map f)).symm.trans ?_
  rw [Hom.ofIsogeny_map, Hom.pullbackDifferential_ofIsogeny]
  exact φ.map_pullbackDifferential_invariantDifferential_eq_smul f hs

/-- Base change along an arbitrary field embedding, including a Galois automorphism. -/
def base : Family L F (f.comp ρ) where
  W i := (D.W i).map f
  action i := (Hom.mapRingHom f).comp (D.action i)
  type i := by
    apply RingHom.ext
    intro z
    change tangent ((D.W i).map f) ((D.action i z).map f) = f (ρ z)
    rw [tangent_map]
    exact congrArg f (DFunLike.congr_fun (D.type i) z)
  inclusion I i j he := by
    obtain ⟨φ,hφ,ht,hfac⟩ := D.inclusion I i j he
    refine ⟨φ.map f, (φ.degree_map f).trans hφ, ?_, ?_⟩
    · intro z
      change ((D.action i z).map f).comp (Hom.ofIsogeny (φ.map f)) =
        (Hom.ofIsogeny (φ.map f)).comp ((D.action j z).map f)
      rw [← Hom.ofIsogeny_map, ← Hom.comp_map, ← Hom.comp_map, ht z]
    · intro z hz hz'
      obtain ⟨ψ,hψ⟩ := hfac z hz hz'
      refine ⟨ψ.map f, ?_⟩
      change (D.action j z).map f = Hom.ofIsogeny ((ψ.map f).comp (φ.map f))
      rw [hψ, Hom.ofIsogeny_map, Isogeny.comp_map]

/-- The same integral character acts on the transported torsion line. -/
theorem base_line {n : ℕ} {i : F.Pic} {q : 𝓞 F.K →ₐ[ℤ] ZMod n}
    {T : (D.W i).toAffine.Point} (ht : addOrderOf T = n) (hl : Line (F := F) (D.action i) q T) :
    addOrderOf (T.mapAlong f f.injective) = n ∧
      Line (F := F) ((D.base f).action i) q (T.mapAlong f f.injective) := by
  constructor
  · let r : (D.W i).toAffine.Point →+ ((D.W i).map f).toAffine.Point :=
      AddMonoidHom.mk' (Point.mapAlong f f.injective) (Point.mapAlong_add f f.injective)
    exact (addOrderOf_injective r (Point.mapAlong_injective f f.injective) T).trans ht
  · intro z k hk
    change ((D.action i z).map f).pointMap (T.mapAlong f f.injective) =
      k • T.mapAlong f f.injective
    rw [Hom.pointMap_map, hl z k hk, Point.mapAlong_zsmul]

#print axioms tangent_map
#print axioms base
#print axioms base_line

end PrimeTwists.Elliptic.Family
