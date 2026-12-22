import IncidenceLiftBasic

/-!
# A uniform bound for primes at which a solution appears

Chevalley's theorem gives a finite family of tests in the parameters
alone. If a modular solution exists and the characteristic-zero fibre
is empty, one of those tests has nonzero integer value divisible by the
prime. Polynomial growth bounds the number of such large primes.
-/

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace TwoMarked.IncidenceLift

variable {σ τ : Type} [Finite σ] [Finite τ]

/-- The tests can be chosen before the integer parameters. In a piece
    V(g₁,...,gₙ) ∖ V(h) of the projection, h nonzero modulo p is still
    nonzero over the integers. Some gᵢ must therefore change from nonzero
    to zero on reduction. -/
theorem divisibilityTests (f : Finset (MvPolynomial (σ ⊕ τ) ℤ)) :
    ∃ t : Finset (MvPolynomial σ ℤ), ∀ u : σ → ℤ,
      (¬∃ x : τ → AlgebraicClosure ℚ, ∀ F ∈ f,
        aeval (Sum.elim (fun i => (u i : AlgebraicClosure ℚ)) x) F = 0) →
      ∀ p : ℕ, p.Prime →
      (∃ x : τ → ZMod p, ∀ F ∈ f,
        aeval (Sum.elim (fun i => (u i : ZMod p)) x) F = 0) →
      ∃ G ∈ t, eval u G ≠ 0 ∧ (p:ℤ) ∣ eval u G := by
  obtain ⟨S,hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (projection_constructible f)
  refine ⟨S.biUnion (fun b => univ.image b.g), ?_⟩
  intro u hu p hp hx
  let : Fact p.Prime := ⟨hp⟩
  have hp' := mem_of_solution f u hx
  rw [← hS, PrimeSpectrum.ConstructibleSetData.toSet] at hp'
  obtain ⟨b,hb⟩ := Set.mem_iUnion.mp hp'
  obtain ⟨hb,hs⟩ := Set.mem_iUnion.mp hb
  have hg (i) : (p:ℤ) ∣ eval u (b.g i) := by
    have h := (PrimeSpectrum.mem_zeroLocus _ _).mp hs.1 (Set.mem_range_self i)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (RingHom.mem_ker.mp h)
  by_contra h
  apply hu
  apply solution_of_mem
  rw [← hS, PrimeSpectrum.ConstructibleSetData.toSet]
  refine Set.mem_iUnion.mpr ⟨b,Set.mem_iUnion.mpr ⟨hb,?_,?_⟩⟩
  · apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
    rintro G ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    by_contra he
    exact h ⟨_, mem_biUnion.mpr ⟨b,hb,mem_image_of_mem _ (mem_univ i)⟩, he,hg i⟩
  intro hsec
  apply hs.2
  apply (PrimeSpectrum.mem_zeroLocus _ _).mpr
  intro G hG
  have he : eval u G = 0 :=
    RingHom.mem_ker.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hsec hG)
  exact RingHom.mem_ker.mpr (show (eval u G : ZMod p) = 0 from by rw [he,Int.cast_zero])

omit [Finite σ] in
theorem bounded_large_primes (t : Finset (MvPolynomial σ ℤ)) (C : ℕ) :
    ∃ L : ℕ, ∀ (U : ℝ), 2 ≤ U → ∀ u : σ → ℤ, (∀ i, |(u i : ℝ)| ≤ U^C) →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ U ≤ (p:ℝ) ∧
      ∃ G ∈ t, eval u G ≠ 0 ∧ (p:ℤ) ∣ eval u G) → P.card ≤ L := by
  choose D hD using fun g : MvPolynomial σ ℤ => GeometricSieve.mvGrowth g
  let A := 2*C+1
  refine ⟨t.card * (A * t.sup D) + 1,?_⟩
  intro U hU u hu P hP
  let W := ⌊U⌋₊
  have hw : 2 ≤ W := Nat.le_floor (by simpa using hU)
  have hw' : U ≤ (W:ℝ)^2 := by
    have h : U < (W:ℝ)+1 := Nat.lt_floor_add_one _
    have h' : 2 ≤ (W:ℝ) := by exact_mod_cast hw
    nlinarith
  have hv (i) : (u i).natAbs ≤ W^A := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega) (show 2*C ≤ A from Nat.le_succ _))
    have h : ((u i).natAbs:ℝ) ≤ (W:ℝ)^(2*C) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs,pow_mul]
      exact (hu i).trans (pow_le_pow_left₀ (by linarith) hw' _)
    exact_mod_cast h
  let vals := fun G => GeometricSieve.largeDivisors W (eval u G).natAbs
  have hb (G) (hG : G ∈ t) : (vals G).card ≤ A * t.sup D := by
    have ha : 2 ≤ W^A := hw.trans (Nat.le_self_pow (by simp [A]) _)
    have h := hD G (W^A) ha u hv
    rw [← pow_mul] at h
    exact (GeometricSieve.largeDivisors_bound hw h).trans
      (Nat.mul_le_mul_left _ (le_sup hG))
  have hc : P ⊆ insert W (t.biUnion vals) := by
    intro p hp
    obtain ⟨hpr,hup,G,hG,hn,hd⟩ := hP p hp
    have hwP : W ≤ p := by
      have h : (W:ℝ) ≤ p := (Nat.floor_le (by linarith : 0 ≤ U)).trans hup
      exact_mod_cast h
    rcases hwP.eq_or_lt with he | hlt
    · exact mem_insert.mpr (Or.inl he.symm)
    exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨G,hG,mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpr,Int.natCast_dvd.mp hd,Int.natAbs_ne_zero.mpr hn⟩,hlt⟩⟩))
  exact (card_le_card hc).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_biUnion_le_card_mul _ _ _ hb) _))

/-- A polynomial system with integer parameters of size at most U^C
    and no geometric characteristic-zero solution can have solutions
    only at a uniformly bounded number of primes p ≥ U. -/
theorem transfer (f : Finset (MvPolynomial (σ ⊕ τ) ℤ)) (C : ℕ) :
    ∃ L : ℕ, ∀ (U : ℝ), 2 ≤ U → ∀ u : σ → ℤ, (∀ i, |(u i : ℝ)| ≤ U^C) →
    (¬∃ x : τ → AlgebraicClosure ℚ, ∀ F ∈ f,
      aeval (Sum.elim (fun i => (u i : AlgebraicClosure ℚ)) x) F = 0) →
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ U ≤ (p:ℝ) ∧ ∃ x : τ → ZMod p,
      ∀ F ∈ f, aeval (Sum.elim (fun i => (u i : ZMod p)) x) F = 0) →
    P.card ≤ L := by
  obtain ⟨t,ht⟩ := divisibilityTests f
  obtain ⟨L,hL⟩ := bounded_large_primes t C
  refine ⟨L,?_⟩
  intro U hU u hu hn P hP
  apply hL U hU u hu P
  intro p hp
  obtain ⟨hpr,hup,hx⟩ := hP p hp
  exact ⟨hpr,hup,ht u hn p hpr hx⟩

end TwoMarked.IncidenceLift

#print axioms TwoMarked.IncidenceLift.transfer
