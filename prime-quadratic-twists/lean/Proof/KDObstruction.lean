import KDBound

/-!
# The one-level obstruction

Two divisibilities force a cubic lower bound for the product in the local
order estimate. The fixed group estimate only allows quadratic growth.
-/

namespace PrimeTwists.Descent

open TauCeti TauCeti.ContCohomology ValuativeRel
open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve

private theorem level_bound {m C r t d N f : ℕ}
    (hm : 0 < m) (hC : 0 < C) (hr : 0 < r) (ht : 0 < t) (hd : 0 < d)
    (h1 : m ∣ C * r) (h2 : m ∣ C * (d * t))
    (hfix : f ≤ 2 * m) (hbound : r ^ 2 * t ≤ 2 * N * f ^ 2) :
    m ≤ 8 * N * C ^ 3 * d := by
  have hl := Nat.le_of_dvd (Nat.mul_pos hC hr) h1
  have ht' := Nat.le_of_dvd (Nat.mul_pos hC (Nat.mul_pos hd ht)) h2
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m ^ 2 by positivity)
  calc
    m ^ 2 * m ≤ (C * r) ^ 2 * (C * (d * t)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) ht'
    _ = C ^ 3 * d * (r ^ 2 * t) := by ring
    _ ≤ C ^ 3 * d * (2 * N * (2 * m) ^ 2) :=
      Nat.mul_le_mul_left _ (hbound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfix 2)))
    _ = m ^ 2 * (8 * N * C ^ 3 * d) := by ring

attribute [-instance] DivisionRing.toRatAlgebra in
/-- At one level exceeding the uniform cutoff, a significant rational-point
evaluation and the auxiliary cocycle evaluation cannot occur together. -/
theorem global_obstruction (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (m : ℕ) (hm : 0 < m) (R : E.toAffine.Point)
    (T : Tate.Points E) (hT : m • T = Tate.rational E R)
    (w : GQ → Tate.Points E) (hw : IsLocallyConstant w)
    (hc : ∀ x y, w (x * y) = w x + Tate.act E x (w y))
    (β : Tate.Points E) (hβ : ∀ g, m • w g = Tate.act E g β - β)
    (H : Subgroup GQ) [H.Normal] (k : ℕ) (hk : H.index ∣ k) (hk0 : k ≠ 0)
    (τ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (b : ℕ) (hb : UniformAt E b) (hb0 : b ≠ 0)
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) (hp : ¬ (Rat.HeightOneSpectrum.primesEquiv v₀).1 ∣ m)
    (hi : ∀ v, v ≠ v₀ → ∀ g ∈ sepInertia (v.adicCompletion ℚ),
      loc (τ v) g ∈ H → w (loc (τ v) g) = 0)
    (σ ι : GQ) (hσ : σ ∈ Set.range (loc (τ v₀))) (hι : ι ∈ Set.range (loc (τ v₀)))
    (hσ2 : ∀ P : Tate.Points E, m • P = 0 → Tate.act E (σ * σ) P = P)
    (hιm : ∀ P : Tate.Points E, m • P = 0 → Tate.act E ι P = P)
    (hιT : Tate.act E ι T = T) (t : ℕ)
    (ht : ∀ X : Tate.Points E, m • (w ι - (Tate.act E ι X - X)) = 0 →
      t ∣ addOrderOf (w ι - (Tate.act E ι X - X)))
    (C : ℕ) (hC : 0 < C)
    (h1 : m ∣ C * addOrderOf (Tate.act E (σ * σ) T - T))
    (h2 : m ∣ C * (H.index * t)) (htpos : 0 < t) (hkpos : 0 < H.index)
    (hfix : Nat.card {P : Tate.Points E // m • P = 0 ∧ Tate.act E σ P = P} ≤ 2 * m)
    (hbig : 8 * (b * k) * C ^ 3 * H.index < m) : False := by
  have hbound := global_bound E m hm R T hT w hw hc β hβ H k hk hk0 τ b hb hb0 v₀ hp hi
    σ ι hσ hι hσ2 hιm hιT t ht
  have hr : 0 < addOrderOf (Tate.act E (σ * σ) T - T) :=
    Nat.pos_of_dvd_of_pos
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (kummer_torsion E m R T hT (σ * σ))) hm
  exact hbig.not_ge (level_bound hm hC hr htpos hkpos h1 h2 hfix hbound)

#print axioms global_obstruction

end PrimeTwists.Descent
