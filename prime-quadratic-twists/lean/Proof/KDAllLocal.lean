import KDLoc
import KDInertia

open TauCeti TauCeti.ContCohomology ValuativeRel
open WeierstrassCurve IsDedekindDomain NumberField
open scoped WeierstrassCurve Classical

namespace PrimeTwists.Descent

attribute [-instance] DivisionRing.toRatAlgebra in
section

private theorem H1pi_nsmul_eq {G M : Type*} [Monoid G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] (c d : Z1 G M) (n : ℕ)
    (h : ∀ σ, d.val σ = n • c.val σ) : H1pi G M d = n • H1pi G M c := by
  rw [← map_nsmul]
  apply congrArg (H1pi G M)
  apply Subtype.ext
  rw [AddSubgroup.coe_nsmul]
  exact funext h

/-- A multiple of a torsion cocycle that becomes an explicit coboundary on all
geometric points is Kummer. Its rational point is the m-fold multiple of that witness. -/
theorem point_coboundary_kummer {F : Type*} [Field F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ) (hm : IsUnit (m : F))
    (c : Z1 (AbsoluteGaloisGroup F) (W.TorsionCoeff m)) (n : ℕ)
    (Q : W.PointCoeff) (hQ : ∀ σ, n • (c.val σ : W.PointCoeff) = σ • Q - Q) :
    n • H1pi _ _ c ∈ (W.kummerMap m hm).range := by
  have hfix : m • Q ∈ H0 (AbsoluteGaloisGroup F) W.PointCoeff := by
    rw [FixedPoints.mem_addSubgroup]
    intro σ
    rw [smul_comm σ m, ← sub_eq_zero, ← nsmul_sub, ← hQ, smul_comm m n,
      AddSubgroup.torsionBy.nsmul_iff.mp (c.val σ).property, smul_zero]
  obtain ⟨R, hR⟩ := W.mem_H0_pointCoeff_iff.mp hfix
  refine ⟨R, ?_⟩
  rw [kummerMap_eq_H1pi hm hR.symm]
  apply H1pi_nsmul_eq
  intro σ
  apply Subtype.ext
  change (kummerCocycle hR.symm σ : W.PointCoeff) = ((n • c.val σ) : W.TorsionCoeff m)
  rw [coe_kummerCocycle, AddSubgroup.coe_nsmul, hQ]

/-- Localize a representative cohomologous on geometric points to an inertia-zero
cocycle on a finite-index subgroup, then remove the chosen coboundary. -/
theorem loc_inertia_bound {F : Type} [Field F] [Algebra ℚ F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (z : GQ → Tate.Points E) (hz : IsLocallyConstant z)
    (hc : ∀ x y, z (x * y) = z x + Tate.act E x (z y))
    (w : GQ → Tate.Points E) (hU : ∃ U, ∀ g, z g = w g - (Tate.act E g U - U))
    (H : Subgroup GQ) [H.Normal] {k : ℕ} (hk : H.index ∣ k)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure F)
    (hi : ∀ g ∈ sepInertia F, loc τ g ∈ H → w (loc τ g) = 0)
    {b : ℕ} (hb : (max 4 ((E⁄F).localMinimalDiscriminantValuation 𝒪[F])).factorial ∣ b) :
    ∃ Q : (E⁄F).PointCoeff, ∀ g, (b * k) • locPoint E τ (z (loc τ g)) = g • Q - Q := by
  obtain ⟨U, hU⟩ := hU
  let V := locPoint E τ U
  let y := fun g => locPoint E τ (z (loc τ g)) + (g • V - V)
  have hy : Continuous y :=
    (((hz.comp_continuous (loc_continuous τ)).comp (locPoint E τ)).continuous).add
      ((continuous_id.smul continuous_const).sub continuous_const)
  have hyc (g h : AbsoluteGaloisGroup F) : y (g * h) = y g + g • y h := by
    unfold y
    rw [map_mul, hc, map_add, locPoint_act, mul_smul, smul_add, smul_sub]
    abel
  have hyi : ∀ g ∈ sepInertia F ⊓ H.comap (loc τ), y g = 0 := by
    intro g hg
    unfold y V
    rw [hU, hi g hg.1 hg.2, zero_sub, map_neg, map_sub, locPoint_act, neg_add_cancel]
  have hindex : (H.comap (loc τ)).index ∣ k := by
    rw [Subgroup.index_comap]
    exact (H.relIndex_dvd_index_of_normal _).trans hk
  obtain ⟨P, hP⟩ := inertia_bound_of_inter (E⁄F) (finite_unramified_bound (E⁄F))
    (H.comap (loc τ)) hindex y hy hyc hyi
  obtain ⟨d, hd⟩ := show _ ∣ b * k from Nat.mul_dvd_mul_right hb k
  refine ⟨d • P - (b * k) • V, fun g => ?_⟩
  have hg : (b * k) • y g = g • (d • P) - d • P := by
    rw [hd, Nat.mul_comm _ d, mul_smul, hP, smul_sub, smul_comm d g]
  unfold y at hg
  rw [smul_add, smul_sub, smul_comm (b * k) g] at hg
  rw [smul_sub, ← add_sub_cancel_right ((b * k) • locPoint E τ (z (loc τ g)))
    (g • ((b * k) • V) - (b * k) • V), hg]
  abel

/-- The restriction of the multiplied global class satisfies the finite Kummer
condition at any place where the chosen representative has the stated inertia
vanishing. This includes primes dividing the torsion exponent. -/
theorem all_local (E : WeierstrassCurve ℚ) [E.IsElliptic] (m : ℕ) (hm : 0 < m)
    (z : GQ → Tate.Points E) (hz : IsLocallyConstant z)
    (hc : ∀ x y, z (x * y) = z x + Tate.act E x (z y)) (ht : ∀ g, m • z g = 0)
    (w : GQ → Tate.Points E) (hU : ∃ U, ∀ g, z g = w g - (Tate.act E g U - U))
    (H : Subgroup GQ) [H.Normal] {k : ℕ} (hk : H.index ∣ k)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (hi : ∀ g ∈ sepInertia (v.adicCompletion ℚ), loc τ g ∈ H → w (loc τ g) = 0)
    {b : ℕ} (hb : (max 4 ((E⁄(v.adicCompletion ℚ)).localMinimalDiscriminantValuation
      𝒪[v.adicCompletion ℚ])).factorial ∣ b) :
    E.torsionRes τ m ((b * k) • globalClass E m z hz hc ht) ∈
      ((E⁄(v.adicCompletion ℚ)).kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit).range := by
  obtain ⟨Q, hQ⟩ := loc_inertia_bound E z hz hc w hU H hk τ hi hb
  rw [map_nsmul, torsionRes_globalClass]
  exact point_coboundary_kummer _ _ _ _ _ Q hQ

#print axioms point_coboundary_kummer
#print axioms loc_inertia_bound

#print axioms all_local

end
end PrimeTwists.Descent
