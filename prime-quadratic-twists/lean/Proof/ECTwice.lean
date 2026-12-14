import ECDual
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ordinary

/-!
# Two Frobenius steps on a supersingular curve

Two noncommuting endomorphisms rule out ordinary reduction. Thus the
Verschiebung is purely inseparable and has degree p. Factoring it through
relative Frobenius gives a degree-one map from the second twist.
-/

namespace PrimeTwists.Elliptic

open TauCeti Isogeny WeierstrassCurve

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

theorem twice (W : WeierstrassCurve F) [W.IsElliptic]
    (ss : ∃ x y : Endo W, x * y ≠ y * x) :
    ∃ e : Isogeny ((W.toAffine.map (frobenius F p)).map (frobenius F p)) W.toAffine,
      e.degree = 1 ∧ (relativeFrobeniusIsogeny p W.toAffine).dual =
        e.comp (relativeFrobeniusIsogeny p (W.toAffine.map (frobenius F p))) := by
  obtain ⟨x, y, hxy⟩ := ss
  have hss : W.IsSupersingular p :=
    not_isOrdinary.mp (fun ho => hxy (mul_comm_of_isOrdinary ho x y))
  have hpi := (isSupersingular_iff_isPurelyInseparable_verschiebungIsogeny p W).mp hss
  rw [dual_relativeFrobeniusIsogeny]
  apply frobenius_factor _ (degree_verschiebungIsogeny p W.toAffine)
  rw [inseparableDegree_eq_degree_of_isPurelyInseparable, degree_verschiebungIsogeny]

#print axioms twice

end PrimeTwists.Elliptic
