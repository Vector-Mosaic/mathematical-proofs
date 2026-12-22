import ComponentValuation
import Mathlib.Tactic.ENatToNat

/-! # The possible scale loss at 2 and 3

A short equation primitive for the weights (4,6) need not be minimal at
2 and 3. The weights of c₄ and c₆ show that at most one step is lost.
-/

open WeierstrassCurve ValuativeRel
open scoped Classical

noncomputable section

namespace TwoMarked.Component

variable {p : ℕ} [Fact p.Prime]

open IsDiscreteValuationRing

local notation "K" => ℚ_[p]
local notation "v" => valuation K
local notation "O" => Valuation.valuationSubring (valuation ℚ_[p])


private theorem drop_factor {n k : ℕ} {a b : O} (ha : ¬ (p : O) ^ (k + 1) ∣ a)
    (h : (p : O) ^ (n+k) ∣ a * b) : (p : O) ^ n ∣ b := by
  have hp : Irreducible (p : O) := TauCeti.Padic.irreducible_natCast_self p
  simp only [← addVal_le_iff_dvd, addVal_pow, addVal_uniformizer hp, nsmul_one,
    addVal_mul] at ha h ⊢
  generalize addVal O a = a' at *
  generalize addVal O b = b' at *
  enat_to_nat
  · exact False.elim (ha trivial)
  · omega

private theorem no_dvd_48 : ¬ (p : ℤ) ^ 5 ∣ 48 := by
  have hp := (Fact.out : p.Prime).two_le
  by_cases h : p = 2
  · subst p; norm_num
  intro h'
  have h₁ : (3 : ℤ) ^ 5 ≤ (p : ℤ) ^ 5 := by gcongr; omega
  have h₂ := Int.le_of_dvd (by norm_num : (0 : ℤ) < 48) h'
  omega

private theorem no_dvd_864 : ¬ (p : ℤ) ^ 7 ∣ 864 := by
  have hp := (Fact.out : p.Prime).two_le
  by_cases h : p = 2
  · subst p; norm_num
  intro h'
  have h₁ : (3 : ℤ) ^ 7 ≤ (p : ℤ) ^ 7 := by gcongr; omega
  have h₂ := Int.le_of_dvd (by norm_num : (0 : ℤ) < 864) h'
  omega

private theorem no_dvd_large (h : 3 < p) : ¬ (p : ℤ) ∣ 48 ∧ ¬ (p : ℤ) ∣ 864 := by
  have prime := (Fact.out : p.Prime)
  have h₀ : ¬ (p : ℤ) ∣ (2 * 3)^5 := by
    intro h'
    have hdvd : p ∣ (2 * 3)^5 := by exact_mod_cast h'
    rcases prime.dvd_mul.mp (prime.dvd_of_dvd_pow hdvd) with h₂ | h₃
    · exact (not_le.mpr h) ((Nat.le_of_dvd (by decide) h₂).trans (by decide))
    · exact (not_le.mpr h) (Nat.le_of_dvd (by decide) h₃)
  exact ⟨fun h' => h₀ (h'.trans (by norm_num)), fun h' => h₀ (h'.trans (by norm_num))⟩

theorem scale_dvd (A B : ℤ) (C : VariableChange K)
    [WeierstrassCurve.IsIntegral O (C • model p A B)]
    {u : O} (hu : algebraMap O K u = C.u) :
    u ^ 4 ∣ 48 * (A : O) ∧ u ^ 6 ∣ 864 * (B : O) := by
  constructor
  · refine ⟨-(integralModel O (C • model p A B)).c₄, ?_⟩
    apply IsFractionRing.injective O K
    rw [map_mul, map_ofNat, map_intCast, map_mul, map_pow, map_neg, hu, integralModel_c₄_eq,
      variableChange_c₄, Units.val_inv_eq_inv_val, model_eq]
    simp [short, c₄, b₂, b₄]
    field_simp
    ring
  · refine ⟨-(integralModel O (C • model p A B)).c₆, ?_⟩
    apply IsFractionRing.injective O K
    rw [map_mul, map_ofNat, map_intCast, map_mul, map_pow, map_neg, hu, integralModel_c₆_eq,
      variableChange_c₆, Units.val_inv_eq_inv_val, model_eq]
    simp [short, c₆, b₂, b₄, b₆]
    field_simp
    ring

/-- A primitive short equation has at most one positive scale step, possible
only at 2 and 3. This uses c₄ and c₆, with no assumption on reduction type. -/
theorem primitive_scale (A B : ℤ) (hp : ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B))
    (C : VariableChange K) [WeierstrassCurve.IsIntegral O (C • model p A B)]
    {u : O} (hu : algebraMap O K u = C.u) (hu' : v (u : K) < 1) :
    p ≤ 3 ∧ Irreducible u := by
  have hp' : Irreducible (p : O) := TauCeti.Padic.irreducible_natCast_self p
  have hm : u ∈ IsLocalRing.maximalIdeal O :=
    (Valuation.mem_maximalIdeal_iff K v).mpr hu'
  rw [hp'.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
  obtain ⟨ha, hb⟩ := scale_dvd A B C hu
  constructor
  · by_contra! hh
    obtain ⟨h₁,h₂⟩ := no_dvd_large hh
    have h₁' : ¬ (p : O) ^ (0 + 1) ∣ 48 := by
      simpa using mt (p_pow_dvd_intCast (p := p) 1 48).mp (by simpa using h₁)
    have h₂' : ¬ (p : O) ^ (0 + 1) ∣ 864 := by
      simpa using mt (p_pow_dvd_intCast (p := p) 1 864).mp (by simpa using h₂)
    exact hp ⟨(p_pow_dvd_intCast (p := p) 4 A).mp
       (drop_factor h₁' ((pow_dvd_pow_of_dvd hm 4).trans ha)),
      (p_pow_dvd_intCast (p := p) 6 B).mp
       (drop_factor h₂' ((pow_dvd_pow_of_dvd hm 6).trans hb))⟩
  · obtain ⟨w, hw⟩ := hm
    rw [hw]
    refine (irreducible_mul_isUnit ?_).mpr hp'
    by_contra hn
    rw [← IsLocalRing.notMem_maximalIdeal, not_not, hp'.maximalIdeal_eq,
      Ideal.mem_span_singleton] at hn
    have hu₂ : (p : O) ^ 2 ∣ u := by
      rw [hw, sq]
      exact mul_dvd_mul (dvd_refl _) hn
    have h₁' : ¬ (p : O) ^ (4 + 1) ∣ 48 := by
      simpa using mt (p_pow_dvd_intCast (p := p) 5 48).mp (no_dvd_48 (p := p))
    have h₂' : ¬ (p : O) ^ (6 + 1) ∣ 864 := by
      simpa using mt (p_pow_dvd_intCast (p := p) 7 864).mp (no_dvd_864 (p := p))
    have ha' := (pow_dvd_pow_of_dvd hu₂ 4).trans ha
    have hb' := (pow_dvd_pow_of_dvd hu₂ 6).trans hb
    rw [← pow_mul] at ha' hb'
    exact hp ⟨(p_pow_dvd_intCast (p := p) 4 A).mp (drop_factor h₁' ha'),
      (p_pow_dvd_intCast (p := p) 6 B).mp (drop_factor h₂' hb')⟩

end TwoMarked.Component
