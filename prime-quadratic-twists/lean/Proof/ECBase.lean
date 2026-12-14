import PrimeTwists.OrderTate
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Determinant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic

/-!
# Endomorphisms and torsion coordinates of an elliptic curve

This file fixes notation for honest elliptic curves over the algebraic
closure of a finite field. The lifts to matrices and the normalized
bases used below are constructed in the following files.
-/

noncomputable section
namespace PrimeTwists.Elliptic
open TauCeti Orientations OrderTate Matrix
open scoped Classical WeierstrassCurve

variable {F : Type} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]
abbrev Endo := Isogeny.Hom W.toAffine W.toAffine
variable [DecidableEq F]
abbrev Tor (r : ℕ) := AddSubgroup.torsionBy W.toAffine.Point (r : ℤ)
abbrev Frame (r : ℕ) := Plane r ≃ₗ[ZMod r] Tor W r

variable [IsAlgClosed F] {r : ℕ} [Fact r.Prime]

def Normalized (hr : (r : F) ≠ 0) (u : Additive (rootsOfUnity r F)) (e : Frame W r) : Prop :=
  ∀ x y, Isogeny.weilPairingBilin W r hr (e x) (e y) = form r x y • u

structure Matrices (e : Frame W r) where
  rep : Endo W →+* Matrix (Fin 2) (Fin 2) ℤ_[r]
  det : ∀ f, (rep f).det = (f.degree : ℤ_[r])
  first : ∀ (f : Endo W) x, e (PadicInt.toZMod.mapMatrix (rep f) *ᵥ x) = f.torsionLinearMap r (e x)

end PrimeTwists.Elliptic
