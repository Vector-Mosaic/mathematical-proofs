import PrimeTwists.TateReductionPlace

/-!
# Conjugacy of valuations on a finite Galois layer

A valuation above p has a prime ideal as its center on the algebraic
integers. Local denominators at this prime determine which field elements
are integral. Galois transitivity on primes then relates any two valuations
above p, even when their value groups differ.
-/

open IsDedekindDomain NumberField
open scoped Pointwise
noncomputable section
namespace PrimeTwists.Descent

section FiniteLayer
variable {L : Type} [Field L]
  {Γ Γ' : Type*} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ']
  {p : ℕ} [Fact p.Prime] (w : Valuation L Γ)

private theorem bounds_integer (a : 𝓞 L) : w a ≤ 1 := by
  have ha : IsIntegral w.valuationSubring (a : L) :=
    (show IsIntegral ℤ (a : L) from a.property).tower_top
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
  rw [← hb]
  exact b.property

private def integerMap : 𝓞 L →+* w.valuationSubring :=
  (algebraMap (𝓞 L) L).codRestrict _ (fun a => bounds_integer w a)

private def centerIdeal : Ideal (𝓞 L) :=
  (IsLocalRing.maximalIdeal w.valuationSubring).comap (integerMap w)

private instance : (centerIdeal w).IsPrime :=
  Ideal.comap_isPrime _ _

private theorem mem_centerIdeal (a : 𝓞 L) :
    a ∈ centerIdeal w ↔ w a < 1 :=
  Valuation.mem_maximalIdeal_iff (v := w)

private theorem center_lies (hw : w p < 1) :
    (centerIdeal w).LiesOver (Ideal.span {(p : ℤ)}) := by
  apply Ideal.LiesOver.mk
  apply (Int.ideal_span_isMaximal_of_prime p).eq_of_le
    (Ideal.IsPrime.ne_top inferInstance)
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under, mem_centerIdeal]
  simpa using hw

variable [NumberField L]

private theorem center_not_bot (hw : w p < 1) : centerIdeal w ≠ ⊥ := by
  have h : (p : 𝓞 L) ∈ centerIdeal w := (mem_centerIdeal w _).mpr (by simpa using hw)
  intro he
  rw [he, Ideal.mem_bot] at h
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h

/-- Clearing a local denominator preserves the comparison with one. -/
private theorem compare_integral (P : HeightOneSpectrum (𝓞 L))
    (he : ∀ a : 𝓞 L, a ∈ P.asIdeal ↔ w a < 1)
    (x : L) (hx : P.valuation L x ≤ 1) :
    w x ≤ 1 ∧ (w x < 1 ↔ P.valuation L x < 1) := by
  obtain ⟨a, b, hab⟩ := P.exists_primeCompl_mul_eq_of_integer x hx
  let d : L := b.1
  have hd : w d = 1 :=
    (bounds_integer w b.1).antisymm (not_lt.mp (fun h => b.2 ((he _).mpr h)))
  have hP : P.valuation L d = 1 := (P.valuation_eq_one_iff_notMem (K := L)).2 b.2
  have ha : x * d = a := hab
  have h₁ : w x = w a := by rw [← ha, map_mul, hd, mul_one]
  have h₂ : P.valuation L x = P.valuation L a := by rw [← ha, map_mul, hP, mul_one]
  rw [h₁, h₂]
  exact ⟨bounds_integer w a, (he a).symm.trans (P.valuation_lt_one_iff_mem a).symm⟩

private theorem center_equiv (P : HeightOneSpectrum (𝓞 L))
    (he : ∀ a : 𝓞 L, a ∈ P.asIdeal ↔ w a < 1) :
    w.IsEquiv (P.valuation L) := by
  apply Valuation.isEquiv_of_val_le_one
  intro x
  by_cases hx : P.valuation L x ≤ 1
  · exact iff_of_true (compare_integral w P he x hx).1 hx
  refine iff_of_false ?_ hx
  have hx' : P.valuation L x⁻¹ < 1 := by
    rw [Valuation.map_inv]
    exact inv_lt_one_of_one_lt₀ (not_le.mp hx)
  have hi := (compare_integral w P he x⁻¹ hx'.le).2.mpr hx'
  have hn := (P.valuation L).pos_iff.mp (zero_lt_one.trans (not_le.mp hx))
  rw [Valuation.map_inv, inv_lt_one₀ (w.pos_iff.mpr hn)] at hi
  exact not_le.mpr hi

/-- Two valuations on a finite Galois layer above the same prime differ by a Galois action. -/
theorem finite_place_conjugacy [IsGalois ℚ L] (v : Valuation L Γ')
    (hw : w p < 1) (hv : v p < 1) :
    ∃ σ : Gal(L/ℚ), ∀ x : L, v (σ x) ≤ 1 ↔ w x ≤ 1 := by
  have := center_lies w hw
  have := center_lies v hv
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Ideal.span {(p : ℤ)}) (centerIdeal w) (centerIdeal v) Gal(L/ℚ)
  let P : HeightOneSpectrum (𝓞 L) := ⟨centerIdeal w, inferInstance, center_not_bot w hw⟩
  have h₁ := center_equiv w P (mem_centerIdeal w)
  have h₂ : (v.comap σ.toRingHom).IsEquiv (P.valuation L) := by
    apply center_equiv
    intro a
    change a ∈ centerIdeal w ↔ v (σ a) < 1
    have he := mem_centerIdeal v (σ • a)
    rw [← hσ, Ideal.smul_mem_pointwise_smul_iff] at he
    exact he
  exact ⟨σ, fun _ => (h₂.trans h₁.symm).le_one_iff_le_one⟩

#print axioms finite_place_conjugacy

end FiniteLayer

/-- All finite subsets of the algebraic closure are contained in finite Galois
layers. Compactness turns finite matching of valuation rings into one choice
of automorphism that works for every element. -/
theorem place_conjugacy {Γ Γ' : Type*}
    [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ']
    {p : ℕ} [Fact p.Prime] (w : Valuation Tate.K Γ) (v : Valuation Tate.K Γ')
    (hw : w p < 1) (hv : v p < 1) :
    ∃ σ : GQ, (v.comap σ.toRingHom).IsEquiv w := by
  classical
  by_contra h
  let bad (x : Tate.K) : Set GQ := {σ | ¬ (v (σ x) ≤ 1 ↔ w x ≤ 1)}
  have ho (x : Tate.K) : IsOpen (bad x) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) x).isLocallyConstant_apply
      {y : Tate.K | ¬ (v y ≤ 1 ↔ w x ≤ 1)}
  have hcover : Set.univ ⊆ ⋃ x, bad x := by
    intro σ _
    by_contra hn
    apply h
    exact ⟨σ, Valuation.isEquiv_of_val_le_one (fun x =>
      of_not_not fun hx => hn (Set.mem_iUnion.mpr ⟨x, hx⟩))⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover bad ho hcover
  let L := FiniteGaloisIntermediateField.adjoin ℚ (s : Set Tate.K)
  let _ : NumberField L := ⟨⟩
  let j := algebraMap L Tate.K
  obtain ⟨a, ha⟩ := finite_place_conjugacy (w.comap j) (v.comap j)
    (p := p) (by rwa [Valuation.comap_apply, map_natCast])
    (by rwa [Valuation.comap_apply, map_natCast])
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective Tate.K a
  obtain ⟨x, hxs, hbad⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ σ))
  let b : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin ℚ (s : Set Tate.K) hxs⟩
  have he : j (a b) = σ x := by
    subst a
    exact σ.restrictNormal_commutes L b
  apply hbad
  have hh := ha b
  rw [Valuation.comap_apply, Valuation.comap_apply, he] at hh
  exact hh

#print axioms place_conjugacy
end PrimeTwists.Descent
