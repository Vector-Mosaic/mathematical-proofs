import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Reciprocity

/-!
# Global reciprocity with one free finite place

Doubling in the first slot kills every archimedean Brauer invariant.
At the remaining finite places, isotropy of the Kummer images leaves
only the exceptional local Tate pairing in the reciprocity sum.
-/

noncomputable section
namespace PrimeTwists.Descent

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open IsDedekindDomain NumberField WeierstrassCurve
open scoped Classical WeierstrassCurve

private theorem arch_double {K : Type} [Field K] [NumberField K] (w : InfinitePlace K)
    (x : Br w.Completion) : (2 : ℕ) • infiniteInvMap w x = 0 := by
  rcases w.isReal_or_isComplex with hw | hw
  · have hx : infiniteInvMap w x ∈ Set.range (infiniteInvMap w) := ⟨x, rfl⟩
    rw [range_infiniteInvMap_of_isReal w hw] at hx
    exact AddSubgroup.torsionBy.nsmul_iff.mp hx
  · rw [infiniteInvMap_eq_zero_of_isComplex w hw, nsmul_zero]

variable {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic]
  (m : ℕ) (hm : IsUnit (m : K))
  (a b : H1 (AbsoluteGaloisGroup K) (E.TorsionCoeff m))
  (τ : ∀ v : HeightOneSpectrum (𝓞 K), SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
  (τ' : ∀ w : InfinitePlace K, SeparableClosure K →ₐ[K] SeparableClosure w.Completion)
  (v₀ : HeightOneSpectrum (𝓞 K))

include τ' in
/-- Doubling the first input kills the single unrestricted finite pairing. -/
theorem reciprocity_of_orthogonal
    (h : ∀ v, v ≠ v₀ →
      (E⁄(v.adicCompletion K)).localTateWeilPairing m
        (by simpa using hm.map (algebraMap K (v.adicCompletion K)))
        (E.torsionRes (τ v) m b) (E.torsionRes (τ v) m a) = 0) :
    (E⁄(v₀.adicCompletion K)).localTateWeilPairing m
      (by simpa using hm.map (algebraMap K (v₀.adicCompletion K)))
      (E.torsionRes (τ v₀) m (2 • b)) (E.torsionRes (τ v₀) m a) = 0 := by
  have := hm.neZero_natCast
  have hs := E.finsum_toRatAddCircle_localTateWeilPairing_add_sum_infiniteInvMap_eq_zero
    m hm (2 • b) a τ τ'
  rw [finsum_eq_single _ v₀ (fun v hv => ?_), Finset.sum_eq_zero (fun w _ => ?_), add_zero] at hs
  · exact ZMod.toRatAddCircle_injective m (hs.trans (map_zero _).symm)
  · rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, map_nsmul, arch_double]
  · rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, h v hv, nsmul_zero, map_zero]

include τ' in
/-- Two classes in the Kummer images away from one finite place have
orthogonal restrictions there after doubling the first argument. -/
theorem reciprocity_of_kummer
    (ha : ∀ v, v ≠ v₀ → E.torsionRes (τ v) m a ∈
      ((E⁄(v.adicCompletion K)).kummerMap m
        (by simpa using hm.map (algebraMap K (v.adicCompletion K)))).range)
    (hb : ∀ v, v ≠ v₀ → E.torsionRes (τ v) m b ∈
      ((E⁄(v.adicCompletion K)).kummerMap m
        (by simpa using hm.map (algebraMap K (v.adicCompletion K)))).range) :
    (E⁄(v₀.adicCompletion K)).localTateWeilPairing m
      (by simpa using hm.map (algebraMap K (v₀.adicCompletion K)))
      (E.torsionRes (τ v₀) m (2 • b)) (E.torsionRes (τ v₀) m a) = 0 := by
  apply reciprocity_of_orthogonal E m hm a b τ τ' v₀
  intro v hv
  obtain ⟨P,hP⟩ := hb v hv
  obtain ⟨Q,hQ⟩ := ha v hv
  rw [← hP, ← hQ, localTateWeilPairing_kummerMap_kummerMap_eq_zero]

/-- Positive torsion order and no choice required at infinity. This applies in
particular to curves over the rationals. -/
theorem reciprocity_of_kummer_pos (W : WeierstrassCurve K) [W.IsElliptic]
    (m : ℕ) (hm : 0 < m) (a b : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m))
    (τ : ∀ v : HeightOneSpectrum (𝓞 K),
      SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    (v₀ : HeightOneSpectrum (𝓞 K))
    (ha : ∀ v, v ≠ v₀ → W.torsionRes (τ v) m a ∈
      ((W⁄(v.adicCompletion K)).kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit).range)
    (hb : ∀ v, v ≠ v₀ → W.torsionRes (τ v) m b ∈
      ((W⁄(v.adicCompletion K)).kummerMap m (Nat.cast_ne_zero.mpr hm.ne').isUnit).range) :
    (W⁄(v₀.adicCompletion K)).localTateWeilPairing m (Nat.cast_ne_zero.mpr hm.ne').isUnit
      (W.torsionRes (τ v₀) m (2 • b)) (W.torsionRes (τ v₀) m a) = 0 :=
  reciprocity_of_kummer W m (Nat.cast_ne_zero.mpr hm.ne').isUnit a b τ
    (fun _ => IsSepClosed.lift) v₀ ha hb

#print axioms reciprocity_of_orthogonal
#print axioms reciprocity_of_kummer
#print axioms reciprocity_of_kummer_pos
end PrimeTwists.Descent
