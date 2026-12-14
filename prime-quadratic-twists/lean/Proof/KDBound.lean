import KDGlobalSize
import KDLocTest
import KDAllLocal
import KDUniform

/-!
# A global obstruction from two local evaluations

Correct a geometric cocycle by a coboundary to make it torsion-valued.
At places where the rational point has zero local Kummer class, no
inertia condition is needed. At the distinguished place, distinguish the
auxiliary multiples by one automorphism and test the point by another.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti TauCeti.ContCohomology ValuativeRel
open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve

/-- The uniform divisibility property supplied by `uniform_multiplier`. -/
abbrev UniformAt (E : WeierstrassCurve ℚ) [E.IsElliptic] (b : ℕ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ),
    (max 4 ((E⁄(v.adicCompletion ℚ)).localMinimalDiscriminantValuation
      𝒪[v.adicCompletion ℚ])).factorial ∣ b

private theorem order_mul_bound {A : Type} [AddCommGroup A] {m t N : ℕ}
    (hm : 0 < m) (hN : 0 < N) (x : A) (hx : m • x = 0) (ht : t ∣ addOrderOf x) :
    t ≤ N * addOrderOf (N • x) := by
  have hd : addOrderOf (N • x) ∣ m := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, smul_comm, hx, smul_zero]
  apply Nat.le_of_dvd (Nat.mul_pos hN (Nat.pos_of_dvd_of_pos hd hm))
  apply ht.trans
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, Nat.mul_comm, mul_smul, addOrderOf_nsmul_eq_zero]

attribute [-instance] DivisionRing.toRatAlgebra in
section

private theorem uniform_at_adic {E : WeierstrassCurve ℚ} [E.IsElliptic] {b : ℕ}
    (hb : UniformAt E b) (v : HeightOneSpectrum (𝓞 ℚ)) :
    (max 4 ((E⁄(v.adicCompletion ℚ)).localMinimalDiscriminantValuation
      𝒪[v.adicCompletion ℚ])).factorial ∣ b := by
  have ha : HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v =
      (DivisionRing.toRatAlgebra : Algebra ℚ (v.adicCompletion ℚ)) :=
    Subsingleton.elim _ _
  rw [ha]
  exact hb v

/-- A cocycle whose m-fold multiple is a geometric coboundary can be corrected
to one killed by m before passing to continuous cohomology. -/
private theorem torsion_adjust (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (m : ℕ) (hm : 0 < m) (w : GQ → Tate.Points E) (hw : IsLocallyConstant w)
    (hc : ∀ x y, w (x * y) = w x + Tate.act E x (w y))
    (β : Tate.Points E) (hβ : ∀ g, m • w g = Tate.act E g β - β) :
    ∃ z : GQ → Tate.Points E, IsLocallyConstant z ∧
      (∀ x y, z (x * y) = z x + Tate.act E x (z y)) ∧
      (∀ g, m • z g = 0) ∧ ∃ U, ∀ g, z g = w g - (Tate.act E g U - U) := by
  obtain ⟨U,hU⟩ := (E⁄Tate.K).toAffine.nsmul_surjective (Nat.cast_ne_zero.mpr hm.ne') β
  change m • U = β at hU
  refine ⟨fun g => w g - (Tate.act E g U - U), hw.sub (kummer_lc E U), ?_, ?_, U,
    fun _ => rfl⟩
  · intro x y
    simp only [hc, Tate.act_mul, map_sub]
    abel
  · intro g
    rw [nsmul_sub, hβ, nsmul_sub, ← map_nsmul, hU, sub_self]

/-- Two evaluations at one place give a numerical obstruction. The hypotheses
on inertia are needed only away from that place and only where the rational
point has nonzero Kummer class. The order test at the distinguished place
is uniform over all possible coboundary corrections. -/
theorem global_bound_or (E : WeierstrassCurve ℚ) [E.IsElliptic]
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
    (hi : ∀ v, v ≠ v₀ →
      E.torsionRes (τ v) m (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit R) = 0 ∨
      ∀ g ∈ sepInertia (v.adicCompletion ℚ), loc (τ v) g ∈ H → w (loc (τ v) g) = 0)
    (σ ι : GQ) (hσ : σ ∈ Set.range (loc (τ v₀))) (hι : ι ∈ Set.range (loc (τ v₀)))
    (hσ2 : ∀ P : Tate.Points E, m • P = 0 → Tate.act E (σ * σ) P = P)
    (hιm : ∀ P : Tate.Points E, m • P = 0 → Tate.act E ι P = P)
    (hιT : Tate.act E ι T = T) (t : ℕ)
    (ht : ∀ X : Tate.Points E, m • (w ι - (Tate.act E ι X - X)) = 0 →
      t ∣ addOrderOf (w ι - (Tate.act E ι X - X))) :
    (addOrderOf (Tate.act E (σ * σ) T - T)) ^ 2 * t ≤
      (2 * (b * k)) * (Nat.card {P : Tate.Points E // m • P = 0 ∧ Tate.act E σ P = P}) ^ 2 := by
  obtain ⟨z,hz,hzc,hzt,hu⟩ := torsion_adjust E m hm w hw hc β hβ
  have hkum := fun v hv => (hi v hv).imp_right fun hi' =>
    all_local E m hm z hz hzc hzt w hu H hk v (τ v) hi' (uniform_at_adic hb v)
  obtain ⟨U,hU⟩ := hu
  have hd : t ∣ addOrderOf (z ι) := by
    rw [hU]
    exact ht U (by rw [← hU]; exact hzt ι)
  let N := 2 * (b * k)
  let d := addOrderOf (N • z ι)
  have htd : t ≤ N * d := order_mul_bound hm (by unfold N; positivity) _ (hzt ι) hd
  let u := E.torsionRes (τ v₀) m (E.kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit R)
  have hσord : addOrderOf (Tate.act E (σ * σ) T - T) ≤ addOrderOf u := by
    have := adic_h1_finite v₀ (E⁄(v₀.adicCompletion ℚ)) m hp
    apply Nat.le_of_dvd (addOrderOf_pos u)
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    obtain ⟨a,rfl⟩ := hσ
    have he := local_test E (τ v₀) m hm R T hT z hz hzc hzt (a * a)
      (by rw [map_mul]; exact hσ2) 0 (addOrderOf u)
      (by rw [zero_zsmul, natCast_zsmul]; exact (addOrderOf_nsmul_eq_zero u).symm)
    rw [zero_zsmul, natCast_zsmul, map_mul] at he
    exact he.symm
  have hsize := global_size_or E m hm R ((b * k) • globalClass E m z hz hzc hzt)
    τ v₀ hp hkum d
  have hbound : addOrderOf u ^ 2 * d ≤
      Nat.card {P : Tate.Points E // m • P = 0 ∧ Tate.act E σ P = P} ^ 2 := by
    obtain ⟨a,rfl⟩ := hσ
    apply le_trans _ (Nat.pow_le_pow_left (h0_le_fixed E (τ v₀) m hm a) 2)
    apply hsize
    intro i j hij
    obtain ⟨c,rfl⟩ := hι
    have he := local_test E (τ v₀) m hm R T hT z hz hzc hzt c hιm (i * (N : ℤ)) j (by
      rw [mul_smul, natCast_zsmul, ← map_nsmul]
      unfold N
      rw [mul_smul]
      exact hij)
    rw [hιT, sub_self, smul_zero, mul_smul, natCast_zsmul] at he
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr he
  calc
    _ ≤ addOrderOf u ^ 2 * (N * d) := Nat.mul_le_mul (Nat.pow_le_pow_left hσord 2) htd
    _ = N * (addOrderOf u ^ 2 * d) := mul_left_comm _ _ _
    _ ≤ _ := Nat.mul_le_mul_left N hbound

/-- The single-place obstruction when the inertia condition is available
at every other finite place. -/
theorem global_bound (E : WeierstrassCurve ℚ) [E.IsElliptic]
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
      t ∣ addOrderOf (w ι - (Tate.act E ι X - X))) :
    (addOrderOf (Tate.act E (σ * σ) T - T)) ^ 2 * t ≤
      (2 * (b * k)) * (Nat.card {P : Tate.Points E // m • P = 0 ∧ Tate.act E σ P = P}) ^ 2 :=
  global_bound_or E m hm R T hT w hw hc β hβ H k hk hk0 τ b hb hb0 v₀ hp
    (fun v hv => Or.inr (hi v hv)) σ ι hσ hι hσ2 hιm hιT t ht

#print axioms global_bound_or
#print axioms global_bound
end
end PrimeTwists.Descent
