import ProjectionPowers
import ProjectionFibre

/-! # The strict contribution in the intermediate range

The only inputs here are a finite moment bound for the nine-dimensional
dual lattices, and the endpoint representatives for the surviving pairs.
All cap, orbital and summation costs are included in the estimate.
-/
noncomputable section
namespace TwoMarked.Projection
open Finset Orbit Exhaust Moving
open scoped Classical

variable {m N p D : ℕ} {u : Coverage.Quad m} {M : ℚ} {C τ K ε : ℝ}
    {E : Finset StrictPair} {B : StrictPair → Mat ℤ}

theorem nodeCost_le (hε : 0 < ε) (hK : 0 < K) (N p : ℕ) :
    nodeCost K ε N p ≤ K * ((Flags.size N)^ε *
      ((Flags.size N)^12/(p:ℝ)^2)^(0.0551:ℝ)) := by
  have h : 0 ≤ Flags.size N := by unfold Flags.size; positivity
  have hr := root_le_size N
  rw [nodeCost, mul_assoc]
  gcongr

def constantFactor (C K : ℝ) (D : ℕ) : ℝ := 4 * cost D * K * ((8*C^2)^9 + 1)

theorem constantFactor_nonneg (C : ℝ) (hK : 0 < K) (D : ℕ) :
    0 ≤ constantFactor C K D := by unfold constantFactor cost; positivity

theorem prime_estimate (hu : Witnessed u) (hM : M ≠ 0)
    (hB : InjectiveOn E B)
    (hE : ∀ a ∈ E, Represented u N M C τ a (B a) ∧ eligible N p a (B a))
    (hK : 0 < K) (hε : 0 < ε) (hcap : CapBound K ε)
    (hD : DualEstimate D) (hp : rangePrime N p)
    (hτ : 0 ≤ τ) (hN : 3 < Flags.size N) :
    (E.card:ℝ) ≤ constantFactor C K D * Flags.size N^(8-0.0028399+72*τ+ε) *
      (p:ℝ)^(-1.0001:ℝ) := by
  obtain ⟨hq,h₁,h₂⟩ := hp
  obtain ⟨hl,hu'⟩ := band h₁ h₂
  have hh : 1 < Flags.size N := lt_trans (by norm_num) hN
  have hh₀ := zero_lt_one.trans hh
  have h₃ : 3 < (p:ℝ) := by
    refine hN.trans_le (le_trans ?_ hl)
    simpa using Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num : (1:ℝ) ≤ 1.499)
  have hp' := zero_lt_three.trans h₃
  have hd : 0 ≤ cost D := by unfold cost; positivity
  apply (prime_bound hu hM hB hE hK hcap hD hq (by exact_mod_cast h₃)).trans
  apply (mul_le_mul_of_nonneg_left (nodeCost_le hε hK N p)
    (by positivity : 0 ≤ (4:ℝ) * (cost D *
      ((8*(radius C τ N)^2)^9 / (p:ℝ)^2 + (p:ℝ)^(2.5:ℝ))))).trans
  have ha := bound_power (C := C) (ε := ε) hh hτ hp' hl hu'
  have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * cost D * K)
  simpa only [constantFactor, radius, mul_assoc, mul_comm, mul_left_comm] using hb

def middlePrimes (N : ℕ) := (range (N+1)).filter (rangePrime N)

theorem mem_middlePrimes : p ∈ middlePrimes N ↔ rangePrime N p := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  by_contra! hn
  exact (Nat.pow_lt_pow_left hn (by decide : (9:ℕ) ≠ 0)).not_ge
    ((Nat.pow_le_pow_right h.1.pos (by decide : 9 ≤ 50)).trans h.2.2)

/-- The complete finite estimate, before choosing the small parameters. -/
theorem total_estimate (hu : Witnessed u) (hM : M ≠ 0)
    (hB : InjectiveOn E B)
    (hE : ∀ a ∈ E, Admissible u N M C τ a (B a))
    (hK : 0 < K) (hε : 0 < ε) (hcap : CapBound K ε)
    (hD : DualEstimate D)
    (hτ : 0 ≤ τ) (hN : 3 < Flags.size N) :
    (E.card:ℝ) ≤ (constantFactor C K D * summationCost) *
      Flags.size N^(8-0.0028399+72*τ+ε) := by
  let Z := constantFactor C K D * Flags.size N^(8-0.0028399+72*τ+ε)
  have h : (E.card:ℝ) ≤ ∑ p ∈ middlePrimes N, Z * (p:ℝ)^(-1.0001:ℝ) := by
    apply cover_bound E _ (fun a p => eligible N p a (B a))
    · intro a ha
      obtain ⟨p,hp,h⟩ := (hE a ha).2
      exact ⟨p,mem_middlePrimes.mpr hp,h⟩
    · intro p hp F hF
      exact prime_estimate hu hM (hB.mono fun _ ha => (hF _ ha).1)
        (fun a ha => ⟨(hE a (hF a ha).1).1,(hF a ha).2⟩)
        hK hε hcap hD (mem_middlePrimes.mp hp) hτ hN
  rw [← mul_sum] at h
  have hz := constantFactor_nonneg C hK D
  have hh : 0 < Flags.size N := lt_trans (by norm_num) hN
  apply (h.trans (mul_le_mul_of_nonneg_left (sum_bound _) (by unfold Z; positivity))).trans_eq
  unfold Z
  rw [mul_right_comm]

end TwoMarked.Projection

#print axioms TwoMarked.Projection.total_estimate

