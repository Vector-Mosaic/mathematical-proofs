module

public import PrimeTwists.Tate

@[expose] public section

/-!
# A valuation realizing the chosen absolute Frobenius lift

At each finite Galois layer choose one prime satisfying the congruence.
The primes may be incompatible. Passing to an ultrafilter containing
all final segments produces one valuation ring on the algebraic closure.
Integrality of a fixed element and the Frobenius congruence on it are
tested in the layers containing that element.
-/

noncomputable section

namespace PrimeTwists.TateReduction

open scoped NumberField
open Filter IsDedekindDomain IsLocalRing Tate

abbrev Layer := FiniteGaloisIntermediateField ℚ K

section Finite

variable {F : Type*} [Field F] [NumberField F]
  (w : HeightOneSpectrum (𝓞 F)) {σ : Gal(F/ℚ)} {p : ℕ}

/-- The congruence on algebraic integers at a prime over p. -/
private theorem on_integers (h : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hσ : IsArithFrobAt ℤ σ w.asIdeal) (x : 𝓞 F) :
    w.valuation F (σ (algebraMap (𝓞 F) F x) - (algebraMap (𝓞 F) F x) ^ p) < 1 := by
  have hcard : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = p := by
    rw [← h.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hx := hσ x
  rw [hcard] at hx
  have hy := (w.valuation_lt_one_iff_mem (K := F) _).2 hx
  change w.valuation F (algebraMap (𝓞 F) F (σ • x - x ^ p)) < 1 at hy
  rw [map_sub, map_pow] at hy
  exact hy

/-- The residue congruence extends to every element integral locally
by choosing a denominator outside the prime. -/
theorem on_local_integers (h : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}))
    (hσ : IsArithFrobAt ℤ σ w.asIdeal) (x : F) (hx : w.valuation F x ≤ 1) :
    w.valuation F (σ x - x ^ p) < 1 := by
  obtain ⟨a, b, hab⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  let v := w.valuation F
  let d := algebraMap (𝓞 F) F b.1
  have hd : v d = 1 := (w.valuation_eq_one_iff_notMem (K := F)).2 b.2
  have hf : v (σ d - d ^ p) < 1 := on_integers w h hσ b.1
  have hd' : v (σ d) = 1 := by
    have ht : v (d ^ p) = 1 := by rw [map_pow, hd, one_pow]
    have hh := v.map_add_eq_of_lt_left (hf.trans_eq ht.symm)
    rw [add_sub_cancel, ht] at hh
    exact hh
  have ha : v (σ (x * d) - (x * d) ^ p) < 1 := by
    rw [show x * d = _ from hab]
    exact on_integers w h hσ a
  have hb : v (x ^ p * (σ d - d ^ p)) < 1 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (pow_le_one' hx _)).trans_lt hf
  have he : (σ x - x ^ p) * σ d =
      σ (x * d) - (x * d) ^ p - x ^ p * (σ d - d ^ p) := by
    rw [map_mul, mul_pow]
    ring
  have hlt := v.map_sub_lt ha hb
  rw [← he, map_mul, hd', mul_one] at hlt
  exact hlt

end Finite

theorem finite_valuation (p : ℕ) [Fact p.Prime] (F : Layer) :
    ∃ v : Valuation F (WithZero (Multiplicative ℤ)), v p < 1 ∧
      ∀ x : F, v x ≤ 1 → v ((frob p).restrictNormal F x - x ^ p) < 1 := by
  let : NumberField F := ⟨⟩
  obtain ⟨Q, hQ, hL, hσ⟩ := frob_spec p (Fact.out : p.Prime) F
  have hp : (p : 𝓞 F) ∈ Q := by
    have hp' := (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).1
      (Ideal.mem_span_singleton_self _)
    simpa only [map_natCast] using hp'
  have hne : Q ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hp
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ, hne⟩
  refine ⟨w.valuation F, ?_, on_local_integers w hL hσ⟩
  have h := (w.valuation_lt_one_iff_mem (K := F) _).2 hp
  change w.valuation F (algebraMap (𝓞 F) F (p : 𝓞 F)) < 1 at h
  simpa only [map_natCast] using h

section Limit

abbrev U : Ultrafilter Layer := Ultrafilter.of atTop

variable (p : ℕ) [Fact p.Prime]

def levelVal (F : Layer) : Valuation F (WithZero (Multiplicative ℤ)) :=
  (finite_valuation p F).choose

def levelRing (F : Layer) : Subring K :=
  Subring.map (algebraMap F K) (levelVal p F).valuationSubring.toSubring

private theorem mem_levelRing (F : Layer) (x : K) :
    x ∈ levelRing p F ↔ ∃ a : F, levelVal p F a ≤ 1 ∧ algebraMap F K a = x := by
  rw [levelRing, Subring.mem_map]
  exact Iff.rfl

/-- Each element of the algebraic closure lies in the finite layer on
a final segment, so either it or its inverse belongs to that layer's ring. -/
theorem eventually_integral_or_inverse (x : K) :
    ∀ᶠ F in (U : Filter Layer), x ∈ levelRing p F ∨ x⁻¹ ∈ levelRing p F := by
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop (FiniteGaloisIntermediateField.adjoin ℚ {x})] with F hF
  let a : F := ⟨x, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp hF⟩
  rcases (levelVal p F).valuationSubring.mem_or_inv_mem a with ha | ha
  · exact Or.inl ((mem_levelRing p F _).2 ⟨a, ha, rfl⟩)
  · exact Or.inr ((mem_levelRing p F _).2 ⟨a⁻¹, ha, map_inv₀ (algebraMap F K) a⟩)

def limitRing : Subring K where
  carrier := {x | ∀ᶠ F in (U : Filter Layer), x ∈ levelRing p F}
  zero_mem' := Eventually.of_forall fun F => (levelRing p F).zero_mem
  one_mem' := Eventually.of_forall fun F => (levelRing p F).one_mem
  add_mem' hx hy := (hx.and hy).mono fun F h => (levelRing p F).add_mem h.1 h.2
  mul_mem' hx hy := (hx.and hy).mono fun F h => (levelRing p F).mul_mem h.1 h.2
  neg_mem' hx := hx.mono fun F h => (levelRing p F).neg_mem h

/-- A valuation ring on the algebraic closure adapted to the chosen lift. -/
def place : ValuationSubring K :=
  ValuationSubring.ofSubring (limitRing p)
    (fun x => Ultrafilter.eventually_or.mp (eventually_integral_or_inverse p x))

/-- The associated valuation. -/
def valuation : Valuation K (place p).ValueGroup := (place p).valuation

private theorem valuation_le_iff (x : K) :
    valuation p x ≤ 1 ↔ ∀ᶠ F in (U : Filter Layer), x ∈ levelRing p F :=
  (place p).valuation_le_one_iff x

/-- Strict smallness descends to the limit. If the limit valuation were
at least one, the inverse would belong to the ring on a common layer. -/
private theorem valuation_lt_of_eventually (x : K)
    (hx : ∀ᶠ (F : Layer) in (U : Filter Layer), ∃ a : F, levelVal p F a < 1 ∧ algebraMap F K a = x) :
    valuation p x < 1 := by
  by_contra! h
  have hn := ((valuation p).pos_iff).1 (zero_lt_one.trans_le h)
  have hi : valuation p x⁻¹ ≤ 1 := by
    rw [Valuation.map_inv, inv_le_one₀ (zero_lt_one.trans_le h)]
    exact h
  obtain ⟨F, ⟨a, ha, ha'⟩, hb⟩ := (hx.and ((valuation_le_iff p x⁻¹).1 hi)).exists
  obtain ⟨b, hb, hb'⟩ := (mem_levelRing p F _).1 hb
  have hab : a * b = 1 := by
    apply (algebraMap F K).injective
    rw [map_mul, map_one, ha', hb', mul_inv_cancel₀ hn]
  have hlt : levelVal p F (a * b) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' hb).trans_lt ha
  rw [hab, map_one] at hlt
  exact lt_irrefl _ hlt

/-- The selected valuation lies over p. -/
theorem valuation_prime : valuation p (p : K) < 1 := by
  apply valuation_lt_of_eventually
  exact Eventually.of_forall fun F =>
    ⟨p, (finite_valuation p F).choose_spec.1, map_natCast (algebraMap F K) p⟩

/-- The absolute Frobenius chosen by the simultaneous finite-field
construction satisfies the Frobenius congruence on the whole ring. -/
theorem valuation_frob (x : K) (hx : valuation p x ≤ 1) :
    valuation p (frob p x - x ^ p) < 1 := by
  apply valuation_lt_of_eventually
  filter_upwards [(valuation_le_iff p x).1 hx] with F hF
  obtain ⟨a, ha, rfl⟩ := (mem_levelRing p F x).1 hF
  refine ⟨(frob p).restrictNormal F a - a ^ p, (finite_valuation p F).choose_spec.2 a ha, ?_⟩
  rw [map_sub, AlgEquiv.restrictNormal_commutes, map_pow]

end Limit

/-- Residue characteristic for any valuation above a rational prime. -/
theorem charP_of_lt_one (p : ℕ) [Fact p.Prime] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀) (hp : v p < 1) :
    CharP (ResidueField v.valuationSubring) p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime),
    ← map_natCast (residue v.valuationSubring), residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  change v (algebraMap v.valuationSubring K (p : v.valuationSubring)) < 1
  rwa [map_natCast]

/-- The residue field, with its canonical prime-field algebra. -/
abbrev k (p : ℕ) [Fact p.Prime] := ResidueField (valuation p).valuationSubring

instance residueCharP (p : ℕ) [Fact p.Prime] : CharP (k p) p :=
  charP_of_lt_one p (valuation p) (valuation_prime p)

instance residueAlgebra (p : ℕ) [Fact p.Prime] : Algebra (ZMod p) (k p) :=
  ZMod.algebra (k p) p

theorem two_ne_zero_of_charP (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (F : Type*)
    [Field F] [CharP F p] : (2 : F) ≠ 0 := by
  have h : ¬ p ∣ 2 := mt (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hp
  simpa only [Nat.cast_ofNat] using mt (CharP.cast_eq_zero_iff F p 2).mp h

theorem residue_two_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (2 : k p) ≠ 0 :=
  two_ne_zero_of_charP p hp (k p)

theorem valuation_frob_card (p : ℕ) [Fact p.Prime] (x : K) (hx : valuation p x ≤ 1) :
    valuation p (frob p x - x ^ Fintype.card (ZMod p)) < 1 := by
  rw [ZMod.card]
  exact valuation_frob p x hx

#print axioms on_local_integers
#print axioms place
#print axioms valuation_prime
#print axioms valuation_frob
#print axioms residueCharP
#print axioms residue_two_ne_zero
#print axioms valuation_frob_card

end PrimeTwists.TateReduction
