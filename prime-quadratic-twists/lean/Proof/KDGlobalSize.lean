import KDReciprocity
import KDH1Size
import KDSize

/-!
# Global bound from a single exceptional place

The restriction of a rational point's Kummer class is isotropic everywhere.
At each other place either this restriction vanishes or the auxiliary
class is Kummer. After doubling, its multiples therefore belong to the
orthogonal subgroup at the distinguished place.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti TauCeti.ContCohomology
open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve
attribute [-instance] DivisionRing.toRatAlgebra in
section

/-- Away from the prime divisors of the torsion exponent, global reciprocity
bounds the order of the Kummer class of R in terms of the number of distinct
multiples of the doubled auxiliary class modulo that Kummer class. -/
theorem global_size_or (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (m : ℕ) (hm : 0 < m) (R : E.toAffine.Point)
    (b : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff m))
    (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (hp : ¬ (Rat.HeightOneSpectrum.primesEquiv v₀).1 ∣ m)
    (hb : ∀ v, v ≠ v₀ →
      E.torsionRes (τ v) m (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit R) = 0 ∨
      E.torsionRes (τ v) m b ∈
        ((E⁄(v.adicCompletion ℚ)).kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit).range)
    (t : ℕ) (ht : ∀ i j : ℤ, i • E.torsionRes (τ v₀) m (2 • b) =
      j • E.torsionRes (τ v₀) m (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit R) →
      (t : ℤ) ∣ i) :
    (addOrderOf (E.torsionRes (τ v₀) m
      (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit R))) ^ 2 * t ≤
        Nat.card (H0 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
          ((E⁄(v₀.adicCompletion ℚ)).TorsionCoeff m)) ^ 2 := by
  have hu : IsUnit (m : ℚ) := (Nat.cast_ne_zero.mpr hm.ne').isUnit
  have hv : IsUnit (m : v₀.adicCompletion ℚ) := (Nat.cast_ne_zero.mpr hm.ne').isUnit
  have := adic_h1_finite v₀ (E⁄(v₀.adicCompletion ℚ)) m hp
  rw [← adic_h1_card v₀ (E⁄(v₀.adicCompletion ℚ)) m hp]
  refine pairing_size hm.ne' _ ((E⁄(v₀.adicCompletion ℚ)).localTateWeilPairing_bijective m hv)
    _ _ ?_ ?_ t ht
  · rw [E.torsionRes_kummerMap (τ v₀) hu, localTateWeilPairing_kummerMap_kummerMap_eq_zero]
  · refine reciprocity_of_orthogonal E m hu (E.kummerMap m hu R) b τ
      (fun _ => IsSepClosed.lift) v₀ ?_
    intro v hv
    rcases hb v hv with hR | ⟨P,hP⟩
    · rw [hR, map_zero]
    · rw [← hP, E.torsionRes_kummerMap (τ v) hu,
        localTateWeilPairing_kummerMap_kummerMap_eq_zero]

/-- If the auxiliary class is Kummer at every other finite place, the
original single-place estimate follows immediately. -/
theorem global_size (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (m : ℕ) (hm : 0 < m) (R : E.toAffine.Point)
    (b : H1 (AbsoluteGaloisGroup ℚ) (E.TorsionCoeff m))
    (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (v₀ : HeightOneSpectrum (𝓞 ℚ))
    (hp : ¬ (Rat.HeightOneSpectrum.primesEquiv v₀).1 ∣ m)
    (hb : ∀ v, v ≠ v₀ → E.torsionRes (τ v) m b ∈
      ((E⁄(v.adicCompletion ℚ)).kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit).range)
    (t : ℕ) (ht : ∀ i j : ℤ, i • E.torsionRes (τ v₀) m (2 • b) =
      j • E.torsionRes (τ v₀) m (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit R) →
      (t : ℤ) ∣ i) :
    (addOrderOf (E.torsionRes (τ v₀) m
      (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit R))) ^ 2 * t ≤
        Nat.card (H0 (AbsoluteGaloisGroup (v₀.adicCompletion ℚ))
          ((E⁄(v₀.adicCompletion ℚ)).TorsionCoeff m)) ^ 2 :=
  global_size_or E m hm R b τ v₀ hp (fun v hv => Or.inr (hb v hv)) t ht

#print axioms global_size_or
#print axioms global_size
end
end PrimeTwists.Descent
