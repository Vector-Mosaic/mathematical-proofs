import ECBase

/-!
# From an actual isogeny to the change of torsion coordinates

The same nonzero root of unity is used on both curves. Duality
turns its exponent into the determinant multiplier, including for
inseparable isogenies.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open TauCeti Orientations OrderTate Matrix
open scoped Classical WeierstrassCurve

variable {F : Type} [Field F] [DecidableEq F] [IsAlgClosed F]
    {W V : WeierstrassCurve F} [W.IsElliptic] [V.IsElliptic]
    {r : ℕ} [Fact r.Prime] {u : Additive (rootsOfUnity r F)}
    {e : Frame W r} {e' : Frame V r}

/-- The point map of an isogeny, in the two chosen coordinates. -/
def transport (e : Frame W r) (e' : Frame V r) (φ : Isogeny W.toAffine V.toAffine) :
    Plane r →ₗ[ZMod r] Plane r :=
  e'.symm.toLinearMap.comp (((Isogeny.Hom.ofIsogeny φ).torsionLinearMap r).comp e.toLinearMap)

omit [IsAlgClosed F] in
theorem transport_apply (φ : Isogeny W.toAffine V.toAffine) (x : Plane r) :
    e' (transport e e' φ x) = (Isogeny.Hom.ofIsogeny φ).torsionLinearMap r (e x) :=
  e'.apply_symm_apply _

set_option maxHeartbeats 1000000 in
theorem transport_form (hr : (r : F) ≠ 0) (hu : u ≠ 0) (he : Normalized W hr u e)
    (he' : Normalized V hr u e') (φ : Isogeny W.toAffine V.toAffine) (x y : Plane r) :
    form r (transport e e' φ x) (transport e e' φ y) = (φ.degree : ZMod r) * form r x y := by
  apply smul_left_injective _ hu
  dsimp only
  rw [← he', mul_smul, ← he, Nat.cast_smul_eq_nsmul, transport_apply, transport_apply]
  rw [Isogeny.weilPairingBilin_apply, Isogeny.weilPairingBilin_apply]
  exact φ.weilPairing_eq_degree_nsmul_weilPairing r hr
    (Isogeny.Hom.torsionLinearMap_apply (Isogeny.Hom.ofIsogeny φ) r (e x)).symm
    (Isogeny.Hom.torsionLinearMap_apply (Isogeny.Hom.ofIsogeny φ) r (e y)).symm

omit [IsAlgClosed F] in
theorem transport_intertwines (M : Matrices W e) (N : Matrices V e')
    (φ : Isogeny W.toAffine V.toAffine) (x : Endo W) (y : Endo V)
    (h : y.comp (Isogeny.Hom.ofIsogeny φ) = (Isogeny.Hom.ofIsogeny φ).comp x)
    (v : Plane r) :
    PadicInt.toZMod.mapMatrix (N.rep y) *ᵥ transport e e' φ v =
      transport e e' φ (PadicInt.toZMod.mapMatrix (M.rep x) *ᵥ v) := by
  apply e'.injective
  rw [N.first, transport_apply, transport_apply, M.first, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← Isogeny.Hom.torsionLinearMap_comp, h,
    Isogeny.Hom.torsionLinearMap_comp]

#print axioms transport_form
#print axioms transport_intertwines
end PrimeTwists.Elliptic
