import ECUnimodular
import ECFactor

/-!
# The integral generator is nonscalar on prime torsion

If θ − m is an r-fold multiple then so is θ − (m + r).
Their degrees are both divisible by r². The difference of the two
norms then forces r to divide 2m − 1, contradicting squarefreeness
of the discriminant. This includes primes ramified in the CM field.
-/

namespace PrimeTwists.Elliptic
open Canonical TauCeti Isogeny
open scoped Classical NumberField WeierstrassCurve

theorem nonscalar {K : Type} [Field K] [IsAlgClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] {F : Domain} {r : ℕ} [Fact r.Prime]
    (a : 𝓞 F.K →+* Endo W) (hc : 0 < F.c) (hΔ : Squarefree (1 - 4*F.c))
    (hr : (r : K) ≠ 0) (m : ℤ) :
    ∃ T : W.toAffine.Point, (r : ℤ) • T = 0 ∧ (a F.theta).pointMap T ≠ m • T := by
  by_contra! hs
  have he : (a F.theta - (m : Endo W)).torsionLinearMap r = 0 := by
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    rw [Hom.torsionLinearMap_apply, Hom.sub_pointMap, ← mul_one (m : Endo W),
      ← zsmul_eq_mul, Hom.zsmul_pointMap, Hom.one_def, Hom.id_pointMap,
      hs T.val T.property, sub_self]
    rfl
  obtain ⟨y, hy⟩ := factor hr _ he
  have hy' : a F.theta - ((m + r : ℤ) : Endo W) = r • (y - 1) := by
    rw [Int.cast_add, Int.cast_natCast, ← sub_sub, hy, smul_sub, nsmul_eq_mul r (1 : Endo W),
      mul_one]
  have hd := quadratic_degree hc _ (quadratic_action (F := F) a) m
  have hd' := quadratic_degree hc _ (quadratic_action (F := F) a) (m + r)
  rw [hy, Hom.degree_nsmul, Nat.cast_mul, Nat.cast_pow] at hd
  rw [hy', Hom.degree_nsmul, Nat.cast_mul, Nat.cast_pow] at hd'
  have hp : Prime (r : ℤ) := Int.prime_iff_natAbs_prime.mpr (by
    simpa only [Int.natAbs_natCast] using (Fact.out : r.Prime))
  let t := ((y - 1).degree : ℤ) - y.degree - 1
  have ht : 2*m - 1 = r * t := by
    apply mul_left_cancel₀ hp.ne_zero
    dsimp only [t]
    linear_combination hd - hd'
  apply hp.not_isUnit
  apply hΔ
  refine ⟨t^2 - 4 * y.degree, ?_⟩
  rw [show 1 - 4*F.c = (2*m - 1)^2 - 4 * (m^2 - m + F.c) by ring, ht, ← hd]
  ring

#print axioms nonscalar
end PrimeTwists.Elliptic
