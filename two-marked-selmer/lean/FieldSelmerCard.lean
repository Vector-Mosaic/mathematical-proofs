import Mathlib
import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.Card
open scoped Classical
open NumberField IsDedekindDomain TauCeti TauCeti.ContCohomology
noncomputable section
namespace TwoMarked.FieldSelmer

/-- The size, rather than the 2-rank, of the class group killed by 2. -/
def h₂ (K : Type*) [Field K] [NumberField K] :=
  Nat.card (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker

variable (K : Type*) [Field K] [NumberField K]

/-- Only one parity bit per exceptional prime is lost, independently
of the local degree or ramification index. -/
theorem square_order {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    Nat.card (selmerGroup (K := K) (S := S) (n := 2)) ≤
      2 ^ (Module.finrank ℚ K + S.ncard) * h₂ K := by
  let : Finite S := hS.to_subtype
  let f := selmerGroup.valuation (K := K) (S := S) (n := 2)
  have hk : Nat.card f.ker = 2 ^ (NumberField.Units.rank K + 1) * h₂ K := by
    unfold f
    rw [selmerGroup.valuation_ker_eq]
    have hle := selmerGroup.monotone (K := K) (n := 2) (Set.empty_subset S)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
      selmerGroup.card_empty_two_eq K (by norm_num), NumberField.Units.finrank_eq]
    rfl
  have hr : Nat.card f.range ≤ 2 ^ S.ncard := by
    have h : Nat.card f.range ≤ Nat.card (S → Multiplicative (ZMod 2)) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    rwa [Nat.card_fun, Nat.card_coe_set_eq, Nat.card_congr Multiplicative.toAdd,
      Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h
  have hd : NumberField.Units.rank K + 1 ≤ Module.finrank ℚ K := by
    unfold NumberField.Units.rank
    have hpos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    have := InfinitePlace.card_add_two_mul_card_eq_rank K
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    omega
  rw [← Subgroup.card_ker_mul_card_range f, hk, pow_add (2 : ℕ) (Module.finrank ℚ K),
    mul_right_comm _ (h₂ K)]
  gcongr

abbrev support (n : ℕ) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | (n : 𝓞 K) ∈ v.asIdeal}

/-- At most the field degree many prime ideals above each prime integer. -/
theorem support_bound {n : ℕ} (hn : n ≠ 0) :
    (support K n).Finite ∧ (support K n).ncard ≤
      Module.finrank ℚ K * n.primeFactors.card := by
  let F (p : ↥n.primeFactors) := (Ideal.span ({(p.val : ℤ)} : Set ℤ)).primesOver (𝓞 K)
  have hF (p) : (F p).Finite := Algebra.QuasiFinite.finite_primesOver _
  let : ∀ p, Finite (F p) := fun p => (hF p).to_subtype
  have h (v : support K n) : ∃ p, v.val.asIdeal ∈ F p := by
    obtain ⟨v,hv⟩ := v
    change (n : 𝓞 K) ∈ v.asIdeal at hv
    rw [Nat.prod_primeFactors_pow_factorization hn, Nat.cast_prod] at hv
    obtain ⟨p,hp,hv'⟩ := Ideal.IsPrime.prod_mem_iff.mp hv
    have hp' := Nat.prime_iff_prime_int.mp (Nat.mem_primeFactors.mp hp).1
    refine ⟨⟨p,hp⟩, inferInstance, (Ideal.liesOver_span_iff v.isPrime.ne_top hp').mpr ?_⟩
    rw [map_natCast]
    rw [Nat.cast_pow] at hv'
    exact v.isPrime.mem_of_pow_mem _ hv'
  choose p hp using h
  let f : support K n → Σ p, ↥(F p) := fun v => ⟨p v, v.val.asIdeal, hp v⟩
  have hi : Function.Injective f := by
    intro v w hvw
    exact Subtype.ext (HeightOneSpectrum.ext
      (congrArg (fun z : Σ p, ↥(F p) => z.snd.val) hvw))
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective f hi), ?_⟩
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective _ hi).trans ?_
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : ↥n.primeFactors, Module.finrank ℤ (𝓞 K) := by
      apply Finset.sum_le_sum
      intro p _
      rw [Nat.card_coe_set_eq]
      exact RamificationInertia.ncard_primesOver_le_finrank _
    _ = _ := by simp [RingOfIntegers.rank, mul_comm]

/-- Bounding unramified Kummer classes by ordinary unramified square
classes, with possible odd valuations above the primes of n. -/
theorem kummer_order (τ : ∀ v : HeightOneSpectrum (𝓞 K),
    SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n) :
    Nat.card (unramifiedOutsideKummerCohomology τ (support K n) 2) ≤
      2 ^ (Module.finrank ℚ K * (1+n.primeFactors.card)) * h₂ K := by
  obtain ⟨hf,hc⟩ := support_bound K hn
  let S := support K n
  have h2K : IsUnit ((2 : ℕ) : K) := by norm_num
  have ha : ∀ v ∉ S, ((2 : ℕ) : 𝓞 K) ∉ v.asIdeal := by
    intro v hv hx
    apply hv
    obtain ⟨m,rfl⟩ := h2
    change (((2 : ℕ) * m : ℕ) : 𝓞 K) ∈ v.asIdeal
    rw [Nat.cast_mul]
    exact v.asIdeal.mul_mem_right _ hx
  let f := (kummerClassMap K 2 h2K).comp
    (QuotientGroup.quotientMulEquivOfEq
      (powerSubgroup_eq_range_powMonoidHom Kˣ 2).symm).toMonoidHom
  let A := selmerGroup (K := K) (S := S) (n := 2)
  have h (c : unramifiedOutsideKummerCohomology τ S 2) : ∃ x : A, (f x).toAdd = c.val := by
    obtain ⟨x,hx,he⟩ := (mem_unramifiedOutsideKummerCohomology_iff_exists h2K ha).1 c.property
    exact ⟨⟨_,hx⟩, by simp only [f, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      QuotientGroup.quotientMulEquivOfEq_mk, kummerClassMap_mk]; exact he⟩
  choose g hg using h
  have hi : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (by rw [← hg a, ← hg b, hab])
  let : Finite A := finite_selmerGroup_of_numberField K S 2 hf
  refine (Nat.card_le_card_of_injective _ hi).trans ((square_order K hf).trans ?_)
  rw [mul_add, mul_one]
  gcongr

end TwoMarked.FieldSelmer
#print axioms TwoMarked.FieldSelmer.kummer_order

