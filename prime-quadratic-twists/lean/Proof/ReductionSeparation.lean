import PrimeTwists.Fibre

/-!
# Separation from the identity after reduction

A multiple of the abscissa by a nonzero rational integer is integral.
The exceptional rational primes therefore work uniformly over every
good place selected by a fibre.
-/

namespace PrimeTwists.Canonical

open scoped Classical WeierstrassCurve
open WeierstrassCurve.Affine IsLocalRing

/-- A fixed nonzero geometric point stays nonzero at every good place
outside a finite set of rational primes. -/
theorem point_away (B : ShortCurve) (x : Tate.Points B.model) (hx : x ≠ 0) :
    ∃ T : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime] (s : Fibre B p), p ∉ T → s.red x ≠ 0 := by
  have halg : IsAlgebraic ℤ x.xCoord :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ Tate.K).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨d, hd, hint⟩ := halg.exists_integral_multiple
  refine ⟨d.natAbs.primeFactors, ?_⟩
  intro p hp s haway hred
  have hc : p.Coprime d.natAbs := hp.out.coprime_iff_not_dvd.mpr (fun h =>
    haway (Nat.mem_primeFactors.mpr ⟨hp.out, h, Int.natAbs_ne_zero.mpr hd⟩))
  have hmul : s.v (d • x.xCoord) ≤ 1 := by
    have h : IsIntegral s.v.valuationSubring (d • x.xCoord) := hint.tower_top
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← ha]
    exact a.property
  rw [zsmul_eq_mul, map_mul, Tate.int_unit_of_coprime s.v s.above hc, one_mul] at hmul
  have hz : Point.reductionHom s.v x = 0 := by
    let e := AddEquiv.cast (M := fun W : WeierstrassCurve s.field => W.toAffine.Point) s.eqn
    apply e.injective
    rw [map_zero]
    exact hred
  exact hmul.not_gt (((Point.reductionHom_eq_zero_iff s.v x).mp hz).resolve_left hx)

#print axioms point_away

end PrimeTwists.Canonical
