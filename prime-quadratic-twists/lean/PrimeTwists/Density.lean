module

public import PrimeTwists.Clopen
public import TauCeti.Algebra.Group.ConjFinite
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.Rat
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
public import TauCeti.NumberTheory.Chebotarev.PrimeCounting.FrobeniusPrimeCount

@[expose] public section

/-!
# Chebotarev for ordinary rational prime counts

Absolute norm identifies the height-one primes of the integers of ℚ with the
rational primes. At every natural cutoff the filtered counts agree. This
transports natural density, including its denominator, to the counts of §6.
-/

namespace PrimeTwists

open Filter
open IsDedekindDomain (HeightOneSpectrum)
open NumberField.Chebotarev
open scoped NumberField Topology

/-- Transport an arbitrary prime ideal filter over ℚ to a filter on rational
primes. Both counts include the endpoint. -/
theorem primeCount_eq_of_absNorm {P : ℕ → Prop} {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    (hP : ∀ v : HeightOneSpectrum (𝓞 ℚ), P (Ideal.absNorm v.asIdeal) ↔ v ∈ S)
    (n : ℕ) : (primeCount P n : ℝ) = TauCeti.primeCount ℚ S (n : ℝ) := by
  classical
  have h := TauCeti.primeSummatory_rat_eq_sum_primesLE
    (fun p => if P p then (1 : ℝ) else 0) (n : ℝ)
  rw [Nat.floor_natCast, Finset.sum_boole] at h
  rw [primeCount, ← h, TauCeti.primeSummatory_apply, TauCeti.primeCount_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Set.indicator_apply, Pi.one_apply, hP v]

/-- The denominator is the ordinary rational prime count. -/
theorem primeCounting_eq_primeCount_univ (n : ℕ) :
    (Nat.primeCounting n : ℝ) = TauCeti.primeCount ℚ Set.univ (n : ℝ) := by
  simpa [primeCount, Nat.primesLE_card_eq_primeCounting] using
    primeCount_eq_of_absNorm (P := fun _ => True) (S := Set.univ) (fun _ => Iff.rfl) n

/-- A natural density for prime ideals over ℚ gives the same relative limit
through natural cutoffs for the corresponding rational primes. -/
theorem tendsto_primeCount_of_absNorm {P : ℕ → Prop} {S : Set (HeightOneSpectrum (𝓞 ℚ))}
    {δ : ℝ} (hP : ∀ v : HeightOneSpectrum (𝓞 ℚ), P (Ideal.absNorm v.asIdeal) ↔ v ∈ S)
    (hd : NumberField.Set.HasNaturalDensity S δ) :
    Tendsto (fun n : ℕ => (primeCount P n : ℝ) / Nat.primeCounting n) atTop (𝓝 δ) := by
  rw [NumberField.Set.hasNaturalDensity_def] at hd
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply (hd.comp hnat).congr'
  filter_upwards with n
  simp only [Function.comp_apply, primeCount_eq_of_absNorm hP n, primeCounting_eq_primeCount_univ n]

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

/-- The prime ideal of ℚ above p is unramified in L with arithmetic Frobenius
in the conjugacy class of g. -/
def InFrobeniusClass (g : L ≃ₐ[ℚ] L) (p : ℕ) : Prop :=
  ∃ v : HeightOneSpectrum (𝓞 ℚ), Ideal.absNorm v.asIdeal = p ∧
    v ∈ frobeniusPrimeSet ℚ L (ConjClasses.mk g)

theorem inFrobeniusClass_absNorm_iff (g : L ≃ₐ[ℚ] L) (v : HeightOneSpectrum (𝓞 ℚ)) :
    InFrobeniusClass g (Ideal.absNorm v.asIdeal) ↔
      v ∈ frobeniusPrimeSet ℚ L (ConjClasses.mk g) := by
  constructor
  · rintro ⟨w, hw, hmem⟩
    exact (Rat.HeightOneSpectrum.absNorm_asIdeal_injective hw) ▸ hmem
  · exact fun hmem => ⟨v, rfl, hmem⟩

/-- Natural Chebotarev density for rational primes in a specified class. -/
theorem tendsto_frobenius (g : L ≃ₐ[ℚ] L) :
    Tendsto (fun n : ℕ => (primeCount (InFrobeniusClass g) n : ℝ) / Nat.primeCounting n)
      atTop (𝓝 ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card (L ≃ₐ[ℚ] L))) :=
  tendsto_primeCount_of_absNorm (inFrobeniusClass_absNorm_iff g)
    (hasNaturalDensity_frobeniusPrimeSet ℚ L (ConjClasses.mk g))

/-- The positive limiting fraction implies a uniform positive lower bound.
Use `(primeProportion_frobenius g).erase S` to discard a finite set S. -/
theorem primeProportion_frobenius (g : L ≃ₐ[ℚ] L) : PrimeProportion (InFrobeniusClass g) :=
  PrimeProportion.of_tendsto
    (div_pos (Nat.cast_pos.mpr (ConjClasses.card_carrier_pos (ConjClasses.mk g)))
      (Nat.cast_pos.mpr Nat.card_pos))
    (tendsto_frobenius g)

#print axioms tendsto_frobenius
#print axioms primeProportion_frobenius

end PrimeTwists
