import ECBase
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential

/-!
# Tangent action of elliptic-curve endomorphisms

The pullback of the invariant differential is a scalar multiple of it.
Pullback reverses composition, and scalar multiplication on this line
gives a ring homomorphism to the base field in every characteristic.
-/

noncomputable section
namespace PrimeTwists.Elliptic

open TauCeti WeierstrassCurve.Affine

variable {F : Type} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

private def multiplier (f : Endo W) : F :=
  f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.exists.choose

private theorem multiplier_spec (f : Endo W) :
    f.pullbackDifferential (invariantDifferential W.toAffine) =
      multiplier W f • invariantDifferential W.toAffine :=
  f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.exists.choose_spec

private theorem multiplier_eq (f : Endo W) {c : F}
    (h : f.pullbackDifferential (invariantDifferential W.toAffine) =
      c • invariantDifferential W.toAffine) : multiplier W f = c :=
  f.existsUnique_pullbackDifferential_invariantDifferential_eq_smul.unique
    (multiplier_spec W f) h

/-- The scalar by which each endomorphism acts on the tangent line at the identity. -/
def tangent : Endo W →+* F where
  toFun := multiplier W
  map_one' := by
    apply multiplier_eq
    rw [Isogeny.Hom.one_def, Isogeny.Hom.pullbackDifferential_id, LinearMap.id_apply, one_smul]
  map_mul' f g := by
    apply multiplier_eq
    rw [Isogeny.Hom.mul_def, Isogeny.Hom.pullbackDifferential_comp, LinearMap.comp_apply,
      multiplier_spec W f, map_smul, multiplier_spec W g, mul_smul]
  map_zero' := by
    apply multiplier_eq
    rw [Isogeny.Hom.pullbackDifferential_zero, LinearMap.zero_apply, zero_smul]
  map_add' f g := by
    apply multiplier_eq
    rw [Isogeny.Hom.pullbackDifferential_add_invariantDifferential,
      multiplier_spec W f, multiplier_spec W g, add_smul]

/-- The tangent multiplier is characterized by pullback of the invariant differential. -/
theorem tangent_spec (f : Endo W) :
    f.pullbackDifferential (invariantDifferential W.toAffine) =
      tangent W f • invariantDifferential W.toAffine :=
  multiplier_spec W f

end PrimeTwists.Elliptic
