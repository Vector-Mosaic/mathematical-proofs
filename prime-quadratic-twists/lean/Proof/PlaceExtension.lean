module

public import Extending
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

@[expose] public section

/-!
# Realizing a specified prime over two

A complex embedding of the coefficient field and a prime above two may
be chosen independently. We first realize the prime in the two-adic
complex numbers, then extend the resulting identification of coefficient
fields. Comparison of multiplicative valuations is the invariant required
for prime transfer. No choice of normalization or ramification index enters.
-/

noncomputable section
namespace PrimeTwists.Aux

open ComplexAdic Cardinal IsDedekindDomain
open scoped Cardinal NumberField Pointwise NNReal

variable {K : Type} [Field K]

private theorem image_integral (f : K →+* B) (a : 𝓞 K) :
    f (algebraMap (𝓞 K) K a) ∈ R := by
  have hint : IsIntegral ℤ (f (algebraMap (𝓞 K) K a)) :=
    IsIntegral.map_of_comp_eq (RingHom.id ℤ) f (by ext; simp) a.property
  obtain ⟨b, h⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (show IsIntegral R (f (algebraMap (𝓞 K) K a)) from hint.tower_top)
  exact h ▸ b.property

private def atIntegers (f : K →+* B) : 𝓞 K →+* R :=
  (f.comp (algebraMap (𝓞 K) K)).codRestrict R (image_integral f)

private def primeOf (f : K →+* B) : Ideal (𝓞 K) :=
  Ideal.comap (atIntegers f) (IsLocalRing.maximalIdeal R)

private theorem mem_primeOf (f : K →+* B) (a : 𝓞 K) :
    a ∈ primeOf f ↔ ‖f (algebraMap (𝓞 K) K a)‖ < 1 := by
  rw [primeOf, Ideal.mem_comap]
  refine (Valuation.mem_maximalIdeal_iff B (Valued.v : Valuation B ℝ≥0)
    (a := atIntegers f a)).trans ?_
  change Valued.v (f (algebraMap (𝓞 K) K a)) < (1 : ℝ≥0) ↔ _
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, PadicComplex.valuation_coe]

private theorem prime_under_two (P : Ideal (𝓞 K)) [P.IsPrime] (hP : (2 : 𝓞 K) ∈ P) :
    Ideal.span {(2 : ℤ)} = P.under ℤ := by
  have : (Ideal.span {(2 : ℤ)}).IsPrime := (Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two
  have hmax := IsPrime.to_maximal_ideal (S := Ideal.span {(2 : ℤ)})
    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact two_ne_zero)
  apply hmax.eq_of_le (Ideal.IsPrime.under ℤ P).ne_top
  rwa [Ideal.span_singleton_le_iff_mem, Ideal.mem_under, map_ofNat]

variable {L : Type} [Field L] [NumberField L]

/-- The Galois group permutes the primes over two transitively. Conjugating
any initial embedding realizes the chosen prime on the ring of integers. -/
private theorem galois_embedding [IsGalois ℚ L] (P : Ideal (𝓞 L)) [P.IsPrime]
    (hP : (2 : 𝓞 L) ∈ P) : ∃ f : L →+* B, ∀ a, a ∈ P ↔ a ∈ primeOf f := by
  let g : L →+* B := (IsAlgClosed.lift (R := ℚ) (S := L) (M := B)).toRingHom
  have hq : (2 : 𝓞 L) ∈ primeOf g := by
    rw [mem_primeOf, map_ofNat, map_ofNat]
    exact norm_two_lt_one
  have hpr : (primeOf g).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 L) Gal(L/ℚ) P (primeOf g)
    ((prime_under_two P hP).symm.trans (prime_under_two _ hq))
  refine ⟨g.comp σ.toRingHom, fun a => ?_⟩
  have h : a ∈ P ↔ σ • a ∈ primeOf g := by
    rw [hσ, Ideal.smul_mem_pointwise_smul_iff]
  rw [h, mem_primeOf, mem_primeOf]
  rfl

variable [NumberField K]

/-- Pass to a prime of the normal closure, then restrict the embedding. -/
private theorem embedding_over (v : HeightOneSpectrum (𝓞 K))
    (hv : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})) :
    ∃ f : K →+* B, ∀ a, a ∈ v.asIdeal ↔ a ∈ primeOf f := by
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField L := ⟨⟩
  let j := (normalClosure.algHomEquiv ℚ K (AlgebraicClosure ℚ)).symm IsAlgClosed.lift
  let : Algebra K L := j.toRingHom.toAlgebra
  obtain ⟨P, hP, hover⟩ := (Ideal.nonempty_primesOver (S := 𝓞 L) v.asIdeal).some
  have h2 : (2 : 𝓞 L) ∈ P := by
    have h : (2 : 𝓞 K) ∈ v.asIdeal := by
      have := (Ideal.mem_of_liesOver v.asIdeal _ (2 : ℤ)).mp (Ideal.mem_span_singleton_self _)
      simpa only [map_ofNat] using this
    simpa only [map_ofNat] using (Ideal.mem_of_liesOver P v.asIdeal 2).mp h
  obtain ⟨τ, hτ⟩ := galois_embedding P h2
  refine ⟨τ.comp (algebraMap K L), fun a => ?_⟩
  rw [Ideal.mem_of_liesOver P v.asIdeal, hτ, mem_primeOf, mem_primeOf]
  rfl

/-- A fraction integral at the prescribed prime has a denominator outside
that prime, hence its image lies in the closed unit ball. Its valuation
ring has dimension one, so any strictly larger valuation ring would be
the whole field. The norm of two rules that out. -/
private theorem compare_values (v : HeightOneSpectrum (𝓞 K))
    (f : K →+* B) (hf : ∀ a, a ∈ v.asIdeal ↔ a ∈ primeOf f) (x y : K) :
    ‖f x‖ ≤ ‖f y‖ ↔ v.valuation K x ≤ v.valuation K y := by
  let w := (Valued.v : Valuation B ℝ≥0).comap f
  have hw (a : K) : ((w a : ℝ≥0) : ℝ) = ‖f a‖ := PadicComplex.valuation_coe 2 (f a)
  have hn : w.valuationSubring ≠ ⊤ := by
    rw [Ne, Valuation.valuationSubring_eq_top_iff, not_not,
      Valuation.isNontrivial_iff_exists_lt_one]
    refine ⟨2, two_ne_zero, ?_⟩
    rw [← NNReal.coe_lt_coe, hw, NNReal.coe_one, map_ofNat]
    exact norm_two_lt_one
  have he : (v.valuation K).IsEquiv w := by
    rw [Valuation.isEquiv_iff_valuationSubring, ← v.valuationSubringAtPrime_eq_valuationSubring]
    refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hn
    intro z hz
    have hz' : v.valuation K z ≤ 1 := v.valuationSubringAtPrime_le_valuation hz
    obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer z hz'
    have hwle (c : 𝓞 K) : w (algebraMap (𝓞 K) K c) ≤ 1 :=
      image_integral f c
    have hb : w (algebraMap (𝓞 K) K b.val) = 1 := by
      apply le_antisymm (hwle _)
      rw [← NNReal.coe_le_coe, hw, NNReal.coe_one]
      exact le_of_not_gt (fun h => b.property ((hf _).mpr ((mem_primeOf f _).mpr h)))
    rw [Valuation.mem_valuationSubring_iff, ← mul_one (w z), ← hb, ← map_mul, hab, hb]
    exact hwle _
  rw [← hw, ← hw, NNReal.coe_le_coe]
  exact (he x y).symm

/-- The chosen complex embedding and prime determine compatible field
identifications for all comparisons, including those involving zero. -/
theorem equiv_at_two (K : Type) [Field K] [NumberField K] (κ : K →+* ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})) :
    ∃ e : ℂ ≃+* B, ∀ x y : K, ‖e (κ x)‖ ≤ ‖e (κ y)‖ ↔ v.valuation K x ≤ v.valuation K y := by
  obtain ⟨f, hf⟩ := embedding_over v hv
  let : Algebra K ℂ := κ.toAlgebra
  let : Algebra K B := f.toAlgebra
  have hK : #K ≤ ℵ₀ := by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ K
  obtain ⟨e, he⟩ := equiv_over_countable K hK
  refine ⟨e, fun x y => ?_⟩
  have he' (z : K) : e (κ z) = f z := he z
  rw [he', he']
  exact compare_values v f hf x y

/-- Realize a prime over two in the form used for prime transfer. -/
theorem embedding_at_two (K : Type) [Field K] [NumberField K] (κ : K →+* ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})) :
    ∃ ι : ℂ →+* B, ∀ x y : K, ‖ι (κ x)‖ ≤ ‖ι (κ y)‖ ↔ v.valuation K x ≤ v.valuation K y := by
  obtain ⟨e, h⟩ := equiv_at_two K κ v hv
  exact ⟨e.toRingHom, h⟩

end PrimeTwists.Aux

