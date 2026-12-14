import SIV
import SITOrbit
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ZSMul

/-!
The odd division polynomial of an integral model has integral coefficients and
leading coefficient q. Consequently inertia is transitive on the x-coordinates
of nonzero q-torsion points reducing to the identity.
-/

namespace PrimeTwists.ShaProof

open Descent WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

variable {q : ℕ} [Fact q.Prime] {W : WeierstrassCurve Tate.K}

local notation "v" => TateReduction.valuation q

private theorem preΨ_root (ho : Odd q) (P : W.toAffine.Point)
    (hp : q • P = 0) (hv : 1 < v P.xCoord) : (W.preΨ q).IsRoot P.xCoord := by
  rcases P with _ | ⟨x, y, hxy⟩
  · rw [← Point.zero_def, Point.xCoord_zero, map_zero] at hv
    exact (hv.not_ge zero_le_one).elim
  have hn := Int.not_even_iff_odd.mpr ((Int.odd_natCast _).mpr ho)
  exact (W.eval_preΨ_eq_zero_iff_zsmul_eq_zero_of_odd hn hxy).mpr
    (zsmul_fromAffine_eq_zero_iff_zsmul_eq_zero.mpr (by rwa [natCast_zsmul]))

theorem inr_xCoord_transitive [W.IsIntegral (v).valuationSubring] (ho : Odd q)
    (hW : ∀ g : GQ, Inr q g → W.map g.toRingHom = W)
    (P Q : W.toAffine.Point) (hp : q • P = 0) (hq : q • Q = 0)
    (hpv : 1 < v P.xCoord) (hqv : 1 < v Q.xCoord) :
    ∃ g : GQ, Inr q g ∧ g P.xCoord = Q.xCoord := by
  refine inr_roots_transitive (q := q) inr_loss (W.preΨ q) ?_ ?_ ?_
    (preΨ_root ho P hp hpv) (preΨ_root ho Q hq hqv) hpv hqv
  · intro n
    let C := integralModel (v).valuationSubring W
    have he : W.preΨ q = (C.preΨ q).map (algebraMap (v).valuationSubring Tate.K) := by
      rw [← map_preΨ, ← WeierstrassCurve.baseChange, baseChange_integralModel_eq]
    rw [he, Polynomial.coeff_map]
    exact ((C.preΨ q).coeff n).property
  · have h₀ : ((q:ℤ):Tate.K) ≠ 0 := by
      rw [Int.cast_natCast]
      exact Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
    have hn := Int.not_even_iff_odd.mpr ((Int.odd_natCast _).mpr ho)
    rw [W.leadingCoeff_preΨ h₀, ite_eq_right hn, Int.cast_natCast]
  · intro g hg
    rw [← W.map_preΨ g.toRingHom, hW g hg]

#print axioms inr_xCoord_transitive

end PrimeTwists.ShaProof
