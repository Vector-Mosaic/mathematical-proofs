import ECPeriodFamily
import ECLineAction
import KDWheelGal

/-!
# The quadratic action on torsion of the principal CM curve

The CM generator acts on geometric torsion through the integral
endomorphism ring. Its quadratic relation survives restriction, and
inertness makes its discriminant a nonsquare in the prime field.
-/
noncomputable section
namespace PrimeTwists.Descent
open Canonical Elliptic Elliptic.Specialize TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

variable {F : Domain} {τ : F.K →ₐ[ℚ] Tate.K} {n : ℕ}
  (D : Family Tate.K F (cmType τ))

/-- The integral expression for the discriminant of the given order. -/
theorem cmTheta_discr (hs : SplitField n F) :
    1 - 4 * F.c = NumberField.discr F.K := by
  have h := hs.2.1.eq
  unfold Domain.c
  omega

theorem cmTheta_nonsquare {p : ℕ} [Fact p.Prime] (hs : SplitField n F)
    (hinert : legendreSym p (NumberField.discr F.K) = -1) :
    ¬ IsSquare (1 - 4 * (F.c : ZMod p)) := by
  rw [← cmTheta_discr hs] at hinert
  simpa using (legendreSym.eq_neg_one_iff p).mp hinert

/-- The endomorphism θ on the p-torsion of the principal curve. -/
def cmTheta (p : ℕ) :
    Tor (D.W 1) p →ₗ[ZMod p] Tor (D.W 1) p :=
  (D.action 1 F.theta).torsionLinearMap p

theorem cmTheta_apply (p : ℕ) (P : Tor (D.W 1) p) :
    (cmTheta D p P).val = (D.action 1 F.theta).pointMap P.val :=
  Hom.torsionLinearMap_apply _ _ _

theorem cmTheta_finrank (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (Tor (D.W 1) p) = 2 := by
  obtain ⟨b⟩ := WeierstrassCurve.nonempty_basis_torsionBy (D.W 1) p
    (Nat.cast_ne_zero.mpr (NeZero.ne p))
  exact (Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2)

theorem cmTheta_relation (p : ℕ) (P : Tor (D.W 1) p) :
    cmTheta D p (cmTheta D p P) = cmTheta D p P - (F.c : ZMod p) • P := by
  have h := quadratic_action (F := F)
    ((Hom.torsionRepresentation (D.W 1).toAffine p).comp (D.action 1))
  rw [← zsmul_one] at h
  rw [Int.cast_smul_eq_zsmul]
  exact DFunLike.congr_fun h P

#print axioms cmTheta_nonsquare
#print axioms cmTheta_apply
#print axioms cmTheta_finrank
#print axioms cmTheta_relation
end PrimeTwists.Descent
