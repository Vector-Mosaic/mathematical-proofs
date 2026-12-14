module

public import PrimeTwists.Class

@[expose] public section

/-!
# Natural density of the witnessing Frobenius class

Removing the exceptional primes preserves the exact Chebotarev limit.
The conclusion concerns the resulting subset of primes satisfying P.
-/

namespace PrimeTwists

open Filter
open scoped Topology

/-- Some subset of the primes satisfying P has positive natural density
relative to all rational primes. -/
def PositiveDensitySubset (P : ℕ → Prop) : Prop :=
  ∃ Q : ℕ → Prop, (∀ p, Q p → p.Prime ∧ P p) ∧
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (primeCount Q n : ℝ) / n.primeCounting) atTop (𝓝 c)

variable {P : ℕ → Prop}

/-- Above the largest exception, the count falls by exactly the number of
primes in S satisfying P. Dividing that constant by π(n) gives a null term. -/
theorem tendsto_primeCount_erase {δ : ℝ}
    (h : Tendsto (fun n : ℕ => (primeCount P n : ℝ) / n.primeCounting) atTop (𝓝 δ))
    (S : Finset ℕ) :
    Tendsto (fun n : ℕ => (primeCount (fun p => P p ∧ p ∉ S) n : ℝ) / n.primeCounting)
      atTop (𝓝 δ) := by
  classical
  let E := S.filter fun p => p.Prime ∧ P p
  have hπ : Tendsto (fun n : ℕ => (n.primeCounting : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hlim := h.sub ((tendsto_const_nhds (x := (E.card : ℝ))).div_atTop hπ)
  rw [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (S.sup id)] with n hn
  let T := (Nat.primesLE n).filter P
  have hE : T.filter (· ∈ S) = E := by
    ext p
    simp only [T, E, Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨⟨_, hp⟩, hP⟩, hs⟩ => ⟨hs, hp, hP⟩,
      fun ⟨hs, hp, hP⟩ => ⟨⟨⟨(Finset.le_sup (f := id) hs).trans hn, hp⟩, hP⟩, hs⟩⟩
  have hc : primeCount P n = E.card + primeCount (fun p => P p ∧ p ∉ S) n := by
    have ht := Finset.card_filter_add_card_filter_not (s := T) (· ∈ S)
    rw [hE] at ht
    change T.card = _
    rw [← ht, add_right_inj]
    unfold primeCount
    apply congrArg Finset.card
    ext p
    simp [T, and_assoc]
  rw [← sub_div, hc, Nat.cast_add, add_sub_cancel_left]

/-- A finite omission preserves the exact conjugacy class fraction. -/
theorem tendsto_frobenius_erase {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (g : Gal(L/ℚ)) (S : Finset ℕ) :
    Tendsto (fun n : ℕ =>
      (primeCount (fun p => InFrobeniusClass g p ∧ p ∉ S) n : ℝ) / n.primeCounting)
      atTop (𝓝 ((Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card Gal(L/ℚ))) :=
  tendsto_primeCount_erase (tendsto_frobenius g) S

theorem InFrobeniusClass.prime {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {g : Gal(L/ℚ)} {p : ℕ} (h : InFrobeniusClass g p) : p.Prime := by
  obtain ⟨v, rfl, _⟩ := h
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
  exact Rat.HeightOneSpectrum.prime_natGenerator v

/-- Retain the witnessing field, class and finite exceptions, together with
the precise value of the positive limit. -/
theorem ChebotarevClass.exact_density (h : ChebotarevClass P) :
    ∃ F : FiniteGaloisIntermediateField ℚ (AlgebraicClosure ℚ),
      let _ : NumberField F := ⟨⟩
      ∃ (g : Gal(F/ℚ)) (S : Finset ℕ),
        let Q := fun p => InFrobeniusClass g p ∧ p ∉ S
        let c := (Nat.card (ConjClasses.mk g).carrier : ℝ) / Nat.card Gal(F/ℚ)
        (∀ p, Q p → p.Prime ∧ P p) ∧ 0 < c ∧
          Tendsto (fun n : ℕ => (primeCount Q n : ℝ) / n.primeCounting) atTop (𝓝 c) := by
  obtain ⟨F, g, S, H⟩ := h
  let : NumberField F := ⟨⟩
  refine ⟨F, g, S, ?_, ?_, tendsto_frobenius_erase g S⟩
  · rintro p ⟨hin, hout⟩
    exact ⟨hin.prime, H p hin.prime hin hout⟩
  · exact div_pos (Nat.cast_pos.mpr (ConjClasses.card_carrier_pos (ConjClasses.mk g)))
      (Nat.cast_pos.mpr Nat.card_pos)

/-- The primes satisfying P contain a subset with positive natural density. -/
theorem ChebotarevClass.density (h : ChebotarevClass P) : PositiveDensitySubset P := by
  obtain ⟨F, g, S, hQ, hpos, hlim⟩ := h.exact_density
  let : NumberField F := ⟨⟩
  exact ⟨fun p => InFrobeniusClass g p ∧ p ∉ S, hQ, _, hpos, hlim⟩

#print axioms tendsto_primeCount_erase
#print axioms ChebotarevClass.exact_density
#print axioms ChebotarevClass.density

end PrimeTwists
