import SingularFlagsBasic
import TransferencePair
import QuarticTensorDisc

/-! Equality and covariance of the discriminants hold over arbitrary rings.
It suffices to prove each identity in the fraction field of the universal
polynomial ring, where the elliptic curve interpretation applies. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap

variable {K F : Type} [CommRing K] [CommRing F]

private theorem scaledΔ {K : Type} [Field K] (M a b r s : K) :
    (weier (M*a) (M^3*b) (M^2*r) (M^2*s)).Δ = M^12 * (weier a b r s).Δ := by
  simp only [weier, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private theorem field_scale {L : Type} [Field L] [CharZero L] (B : Mat L)
    (g : Fin 4 → Orbit.Small L) :
    delta (transform g B) = (factor g)^12 * delta B := by
  rcases h : label B with ⟨a,b,r,s⟩
  have hm : label (transform g B) =
      (factor g * a, (factor g)^3 * b, (factor g)^2 * r, (factor g)^2 * s) := by
    rw [label_transform, h]
    rfl
  change disc (quarticOf (transform g B) 0) = _ * disc (quarticOf B 0)
  rw [disc_quarticOf hm, disc_quarticOf h, scaledΔ]
  ring


theorem map_factor (φ : K →+* F) (g : Fin 4 → Orbit.Small K) :
    φ (factor g) = factor (fun i => φ.mapMatrix (g i)) := by
  simp only [factor, map_mul, RingHom.map_det]

private abbrev Vars := (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 2 × Fin 2)
private abbrev R := MvPolynomial Vars ℤ
private def M : Mat R := Matrix.of fun i j => MvPolynomial.X (.inl (i,j))
private def Gm (i : Fin 4) : Orbit.Small R :=
  Matrix.of fun j k => MvPolynomial.X (.inr (i,j,k))

private def special (B : Mat K) (g : Fin 4 → Orbit.Small K) : R →+* K :=
  MvPolynomial.eval₂Hom (Int.castRingHom K)
    (Sum.elim (fun ij => B ij.1 ij.2) (fun ijk => g ijk.1 ijk.2.1 ijk.2.2))

private theorem specialize_M (B : Mat K) (g : Fin 4 → Orbit.Small K) :
    (special B g).mapMatrix M = B := by
  ext i j
  simp [special, M]

private theorem specialize_Gm (B : Mat K) (g : Fin 4 → Orbit.Small K) :
    (fun i => (special B g).mapMatrix (Gm i)) = g := by
  ext i j k
  simp [special, Gm]

theorem disc_eq (B : Mat K) (i : Fin 4) : disc (quarticOf B i) = delta B := by
  have h : disc (quarticOf M i) = disc (quarticOf M 0) := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_disc, map_disc, map_quarticOf, map_quarticOf]
    exact disc_quarticOf_eq _ _ _
  have e := congrArg (special B 1) h
  rw [map_disc, map_disc, map_quarticOf, map_quarticOf, specialize_M] at e
  exact e

theorem delta_transform (g : Fin 4 → Orbit.Small K) (B : Mat K) :
    delta (transform g B) = (factor g)^12 * delta B := by
  have h : delta (transform Gm M) = (factor Gm)^12 * delta M := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_delta, map_mul, map_pow, map_factor, map_transform, map_delta]
    exact field_scale _ _
  have e := congrArg (special B g) h
  rw [map_delta, map_mul, map_pow, map_factor, map_transform, map_delta,
    specialize_M, specialize_Gm] at e
  exact e

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.delta_transform
#print axioms TwoMarked.SingularFlags.disc_eq
