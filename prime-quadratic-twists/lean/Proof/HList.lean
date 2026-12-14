import KDNeighbor
import ECVeluCoords
import KDNumber

/-!
# A trace written with individual cyclic generators

The indexing set is fixed before choosing a ground field. A generator
in each of the p+1 distinct directions suffices.
-/

noncomputable section
namespace PrimeTwists.Hecke
open Descent Canonical Elliptic Elliptic.Specialize TauCeti Isogeny WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {p : ℕ} {A : Type} [AddCommGroup A]

def Directions (p : ℕ) (u : Fin (p+1) → A) : Prop :=
  (∀ i, addOrderOf (u i) = p) ∧
  ∀ i j, i ≠ j → ∀ r : Fin p, u i ≠ r.val • u j

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] [Fact p.Prime]
  (W : WeierstrassCurve K) [W.IsElliptic]
  (U : W.toAffine.Point) (h : addOrderOf U = p)

abbrev cyclic : AddSubgroup (W⁄K).toAffine.Point :=
  AddSubgroup.zmultiples (Point.equivBaseChangeSelf W.toAffine U)

omit [IsAlgClosed K] [CharZero K] [W.IsElliptic] in
theorem cyclic_card : Nat.card (cyclic W U) = addOrderOf U := by
  rw [cyclic, Nat.card_zmultiples]
  exact addOrderOf_injective (Point.equivBaseChangeSelf W.toAffine).toAddMonoidHom
    (Point.equivBaseChangeSelf W.toAffine).injective U

omit [IsAlgClosed K] [CharZero K] [W.IsElliptic] in
include h in
theorem cyclic_finite : Finite (cyclic W U) :=
  Nat.finite_of_card_ne_zero ((cyclic_card W U).trans_ne (h.trans_ne (Fact.out : p.Prime).ne_zero))

def quotient (h : addOrderOf U = p) : WeierstrassCurve K :=
  letI := cyclic_finite W U h
  veluCurve W.toAffine (cyclic W U)

instance quotient_elliptic (h : addOrderOf U = p) : (quotient W U h).IsElliptic := by
  let := cyclic_finite W U h
  unfold quotient
  infer_instance

def projection (h : addOrderOf U = p) : Isogeny W.toAffine (quotient W U h).toAffine :=
  letI := cyclic_finite W U h
  veluIsogeny W.toAffine (cyclic W U)

theorem projection_degree (h : addOrderOf U = p) : (projection W U h).degree = p := by
  let := cyclic_finite W U h
  exact (degree_veluIsogeny _ _).trans ((cyclic_card W U).trans h)

variable {B : ShortCurve} {n : ℕ} (P : Parameter B n)

def total (p : ℕ) [Fact p.Prime] (a : ℤ)
    (W : WeierstrassCurve Tate.K) [W.IsElliptic] (T : W.toAffine.Point)
    (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u) : Tate.Points B.model :=
  (∑ i, P.overQbar (quotient W (u i) (hu.1 i))
    ((projection W (u i) (hu.1 i)).toPointHom T)) - a • P.overQbar W T

def ctotal (p : ℕ) [Fact p.Prime] (a : ℤ)
    (W : WeierstrassCurve ℂ) [W.IsElliptic] (T : W.toAffine.Point)
    (u : Fin (p+1) → W.toAffine.Point) (hu : Directions p u) : (B.model⁄ℂ).toAffine.Point :=
  (∑ i, P.value (quotient W (u i) (hu.1 i))
    ((projection W (u i) (hu.1 i)).toPointHom T)) - a • P.value W T

end PrimeTwists.Hecke
