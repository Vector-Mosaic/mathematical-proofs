import PrimeTwists.Deligne
import PrimeTwists.TateReductionPlace
import Definitions.Def_GaloisRep_Adic

/-!
# A valuation for any simultaneous arithmetic Frobenius lift

The congruence at all finite Galois levels need not be witnessed by a
compatible family of primes. For the given lift we use the same ultrafilter
as in `TateReductionPlace`, retaining the local congruences on the limit ring.
The congruence also forces the lift to preserve the ring in both directions.
-/

noncomputable section
namespace PrimeTwists.Aux

open Filter IsDedekindDomain IsLocalRing Tate TateReduction
open scoped NumberField

/-- The congruence on the valuation ring determines both its stability and
the induced action on its residue field. -/
private theorem frobenius_of_congruence (p : ℕ) (hp : p.Prime)
    (A : ValuationSubring K) (σ : GQ)
    (h : ∀ x ∈ A, σ x - x ^ p ∈ A.nonunits) : A.IsFrobeniusAt σ p := by
  have hσ : σ ∈ A.decompositionSubgroup ℚ := by
    rw [A.mem_decompositionSubgroup_iff]
    intro x
    constructor
    · intro hx
      by_contra hnot
      have hi : x⁻¹ ∈ A.nonunits := A.inv_mem_nonunits_iff.mpr (Or.inr hnot)
      have hs : x⁻¹ ^ p ∈ A.nonunits := by
        rw [A.mem_nonunits_iff, map_pow]
        exact pow_lt_one₀ zero_le (A.mem_nonunits_iff.mp hi) hp.ne_zero
      have ht := A.nonunits.add_mem (h x⁻¹ (ValuationSubring.nonunits_subset hi)) hs
      rw [sub_add_cancel, map_inv₀, A.inv_mem_nonunits_iff] at ht
      exact hnot ((map_eq_zero_iff σ σ.injective).mp (ht.resolve_right (not_not.mpr hx)) ▸ A.zero_mem)
    · intro hx
      have ht := A.add_mem _ _ (ValuationSubring.nonunits_subset (h x hx)) (pow_mem hx p)
      rwa [sub_add_cancel] at ht
  refine ⟨hσ, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := residue_surjective y
  rw [← ResidueField.residue_smul, ← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    ← ValuationSubring.coe_mem_nonunits_iff]
  exact h x x.property

/-- Choose a valuation above the rational prime in each finite layer. -/
private theorem layer_valuation (p : ℕ) (hp : p.Prime) (σ : GQ)
    (h : IsArithmeticFrobenius p σ) (F : Layer) :
    ∃ v : Valuation F (WithZero (Multiplicative ℤ)), v p < 1 ∧
      ∀ x : F, v x ≤ 1 → v (σ.restrictNormal F x - x ^ p) < 1 := by
  let : NumberField F := ⟨⟩
  obtain ⟨Q, hQ, hL, hσ⟩ := h F
  have hp' : (p : 𝓞 F) ∈ Q := by
    have hm := (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).1
      (Ideal.mem_span_singleton_self _)
    simpa only [map_natCast] using hm
  have hne : Q ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hp'
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp'
  let w : HeightOneSpectrum (𝓞 F) := ⟨Q, hQ, hne⟩
  refine ⟨w.valuation F, ?_, on_local_integers w hL hσ⟩
  have hm := (w.valuation_lt_one_iff_mem (K := F) _).2 hp'
  change w.valuation F (algebraMap (𝓞 F) F (p : 𝓞 F)) < 1 at hm
  simpa only [map_natCast] using hm

/-- If the restriction of σ to each finite Galois layer is arithmetic
Frobenius at some prime above p, a single valuation above p realizes σ
as arithmetic Frobenius on the algebraic closure. -/
theorem valuation_frobenius (p : ℕ) (hp : p.Prime) (σ : GQ)
    (h : IsArithmeticFrobenius p σ) :
    ∃ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime p ∧ A.IsFrobeniusAt σ p := by
  choose v hv hcongr using layer_valuation p hp σ h
  let R (F : Layer) : Subring K :=
    Subring.map (algebraMap F K) (v F).valuationSubring.toSubring
  have mem (F : Layer) (x : K) :
      x ∈ R F ↔ ∃ a : F, v F a ≤ 1 ∧ algebraMap F K a = x := Iff.rfl
  let B : Subring K :=
    { carrier := {x | ∀ᶠ F in (U : Filter Layer), x ∈ R F}
      zero_mem' := Eventually.of_forall fun F => (R F).zero_mem
      one_mem' := Eventually.of_forall fun F => (R F).one_mem
      add_mem' := fun hx hy => (hx.and hy).mono fun F hg => (R F).add_mem hg.1 hg.2
      mul_mem' := fun hx hy => (hx.and hy).mono fun F hg => (R F).mul_mem hg.1 hg.2
      neg_mem' := fun hx => hx.mono fun F hg => (R F).neg_mem hg }
  have hval (x : K) : x ∈ B ∨ x⁻¹ ∈ B := by
    refine Ultrafilter.eventually_or.mp (show ∀ᶠ F in (U : Filter Layer),
      x ∈ R F ∨ x⁻¹ ∈ R F from ?_)
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop (FiniteGaloisIntermediateField.adjoin ℚ {x})] with F hF
    let a : F := ⟨x, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp hF⟩
    rcases (v F).valuationSubring.mem_or_inv_mem a with ha | ha
    · exact Or.inl ((mem F _).2 ⟨a, ha, rfl⟩)
    · exact Or.inr ((mem F _).2 ⟨a⁻¹, ha, map_inv₀ (algebraMap F K) a⟩)
  let A := ValuationSubring.ofSubring B hval
  have small (x : K)
      (hx : ∀ᶠ (F : Layer) in (U : Filter Layer), ∃ a : F, v F a < 1 ∧ algebraMap F K a = x) :
      x ∈ A.nonunits := by
    rw [A.mem_nonunits_iff_or]
    refine or_iff_not_imp_left.mpr fun hne hinv => ?_
    change ∀ᶠ F in (U : Filter Layer), x⁻¹ ∈ R F at hinv
    obtain ⟨F, ⟨a, ha, ha'⟩, hb⟩ := (hx.and hinv).exists
    obtain ⟨b, hb, hb'⟩ := (mem F _).mp hb
    have hab : a * b = 1 := by
      apply (algebraMap F K).injective
      rw [map_mul, map_one, ha', hb', mul_inv_cancel₀ hne]
    have hlt : v F (a * b) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right' hb).trans_lt ha
    rw [hab, map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨A, small p ?_, frobenius_of_congruence p hp A σ ?_⟩
  · exact Eventually.of_forall fun F => ⟨p, hv F, map_natCast (algebraMap F K) p⟩
  · intro x hx
    change ∀ᶠ F in (U : Filter Layer), x ∈ R F at hx
    apply small
    filter_upwards [hx] with F hF
    obtain ⟨a, ha, rfl⟩ := (mem F x).mp hF
    refine ⟨σ.restrictNormal F a - a ^ p, hcongr F a ha, ?_⟩
    rw [map_sub, AlgEquiv.restrictNormal_commutes, map_pow]

#print axioms valuation_frobenius

end PrimeTwists.Aux
