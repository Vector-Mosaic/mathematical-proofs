import Mathlib
import PrimeTwists.Tate
import PrimeTwists.Silverman
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure

/-! The Galois representation on the geometric points killed by a prime. -/

noncomputable section
namespace PrimeTwists.ShaProof

open scoped Classical WeierstrassCurve
open Filter

abbrev modTorsion (E : ShortCurve) (ℓ : ℕ) :=
  AddSubgroup.torsionBy (Tate.Points E.model) (ℓ : ℤ)

variable (E : ShortCurve) (ℓ : ℕ) [Fact ℓ.Prime]

instance modTorsion_finite : Finite (modTorsion E ℓ) :=
  (E.model⁄Tate.K).finite_torsionBy (Int.natCast_ne_zero.mpr (NeZero.ne ℓ))

theorem modTorsion_card : Nat.card (modTorsion E ℓ) = ℓ^2 :=
  (E.model⁄Tate.K).natCard_torsionBy (n := (ℓ : ℤ))
    (by rw [Int.cast_natCast]; exact Nat.cast_ne_zero.mpr (NeZero.ne ℓ))

/-- The restriction of the geometric point action to the prime torsion. -/
def modAction : GQ →* (modTorsion E ℓ ≃ₗ[ZMod ℓ] modTorsion E ℓ) where
  toFun g := ((Tate.act E.model g).torsionByCongr ℓ).toLinearEquiv (fun a x => by
    rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul])
  map_one' := by
    apply LinearEquiv.ext
    intro P
    apply Subtype.ext
    exact WeierstrassCurve.Affine.Point.map_id P.val
  map_mul' g h := by
    apply LinearEquiv.ext
    intro P
    apply Subtype.ext
    exact Tate.act_mul E.model g h P.val

theorem modAction_apply (g : GQ) (P : modTorsion E ℓ) :
    (modAction E ℓ g P).val = Tate.act E.model g P.val := rfl

theorem modAction_locallyConstant : IsLocallyConstant (modAction E ℓ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  suffices h : ∀ᶠ t in nhds g, ∀ P, modAction E ℓ t P = modAction E ℓ g P by
    exact h.mono fun t ht => LinearEquiv.ext ht
  rw [Filter.eventually_all]
  intro P
  simp only [Subtype.ext_iff, modAction_apply]
  exact (IsLocallyConstant.iff_eventually_eq _).mp (Tate.act_locallyConstant E.model P.val) g

end PrimeTwists.ShaProof
