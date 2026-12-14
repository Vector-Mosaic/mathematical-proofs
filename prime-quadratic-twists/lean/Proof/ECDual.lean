import ECBase
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation

/-!
# Duals of separable isogenies of degree equal to the characteristic

The dual cannot be separable, so its inseparable degree is the whole
prime degree. After one relative Frobenius the remaining map has degree one.
-/

namespace PrimeTwists.Elliptic

open TauCeti Isogeny

variable {F : Type} [Field F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- A map of degree p with inseparable degree divisible by p factors
through the single Frobenius step with a degree-one map remaining. -/
theorem frobenius_factor {U Z : WeierstrassCurve.Affine F} (φ : Isogeny U Z)
    (hd : φ.degree = p) (hi : p ∣ φ.inseparableDegree) :
    ∃ e : Isogeny (U.map (frobenius F p)) Z,
      e.degree = 1 ∧ φ = e.comp (relativeFrobeniusIsogeny p U) := by
  have hfield := (fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff
    p φ (n := 1)).mpr (by rwa [pow_one])
  rw [fieldRange_iterateRelativeFrobeniusIsogeny, pow_one,
    ← fieldRange_relativeFrobeniusIsogeny] at hfield
  obtain ⟨e, he, _⟩ := (existsUnique_comp_eq_iff_fieldRange_le _ _).mpr hfield
  refine ⟨e, ?_, he.symm⟩
  rw [← he, degree_comp, degree_relativeFrobeniusIsogeny] at hd
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos (hd.trans (one_mul p).symm)

variable {W V : WeierstrassCurve F} [W.IsElliptic] [V.IsElliptic]

theorem dual_frobenius (μ : Isogeny W.toAffine V.toAffine) (hm : μ.degree = p)
    (hs : Algebra.IsSeparable μ.fieldPullback.fieldRange W.toAffine.FunctionField) :
    ∃ e : Isogeny (V.toAffine.map (frobenius F p)) W.toAffine,
      e.degree = 1 ∧ μ.dual = e.comp (relativeFrobeniusIsogeny p V.toAffine) := by
  have hd : μ.dual.degree = p := μ.degree_dual.trans hm
  have hi : p ∣ μ.dual.inseparableDegree := by
    have hmul : p ∣ (μ.dual.comp μ).inseparableDegree := by
      rw [dual_comp]
      exact dvd_inseparableDegree_mulByIntIsogeny W.toAffine p _
        (by rw [Int.cast_natCast, hm, CharP.cast_eq_zero F p])
    rwa [inseparableDegree_comp, μ.inseparableDegree_eq_one_iff_isSeparable.mpr hs,
      mul_one] at hmul
  exact frobenius_factor μ.dual hd hi

#print axioms dual_frobenius

end PrimeTwists.Elliptic
