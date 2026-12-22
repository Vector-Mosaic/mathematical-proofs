import ProjectionSum

/-! The loss from taking the integer twelfth root is at most 2⁸. -/
noncomputable section
namespace TwoMarked.Projection
open Filter Topology Finset Orbit Exhaust Moving Flags

theorem middle_limit_of_dual {D : ℕ} (hD : DualEstimate D)
    {m : ℕ} {u : Coverage.Quad m} (hu : Witnessed u)
    (E : ℕ → Finset StrictPair) (B : ℕ → StrictPair → Mat ℤ)
    {M : ℚ} (hM : M ≠ 0) {C τ : ℝ}
    (hτ : 0 ≤ τ) (hc : 72*τ ≤ 0.001)
    (hE : ∀ᶠ N in atTop, ∀ a ∈ E N, Admissible u N M C τ a (B N a))
    (hB : ∀ᶠ N in atTop, InjectiveOn (E N) (B N)) :
    Tendsto (fun N : ℕ => ((E N).card:ℝ)/(Nat.nthRoot 12 N:ℝ)^8) atTop (𝓝 0) := by
  have hε : (0:ℝ) < 0.001 := by norm_num
  obtain ⟨K,hK,hcap⟩ := cap_bound hε
  let δ : ℝ := 0.0028399 - 72*τ - 0.001
  have hδ : 0 < δ := by unfold δ; linarith only [hc]
  let L := constantFactor C K D * summationCost
  have ht := ((tendsto_rpow_neg_atTop hδ).comp size_tends).const_mul (L*2^8)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [size_tends.eventually (eventually_gt_atTop (3:ℝ)),
    Frequency.root_atTop.eventually (eventually_ge_atTop 1), hE, hB] with N hN hn he hb
  have hh : 0 < Flags.size N := lt_trans (by norm_num) hN
  have hr : 0 < (Nat.nthRoot 12 N:ℝ) := by exact_mod_cast hn
  have h := total_estimate hu hM hb he hK hε hcap hD hτ hN
  change _ ≤ L * (2:ℝ)^8 * (Flags.size N)^(-δ)
  calc
    _ ≤ ((E N).card : ℝ) / (Flags.size N)^8 * (2:ℝ)^8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity),
        mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le (size_le N hn) _) (by positivity)
    _ ≤ (L * (Flags.size N)^(8-0.0028399+72*τ+0.001)) / (Flags.size N)^8 * (2:ℝ)^8 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_natCast (Flags.size N) 8, ← Real.rpow_sub hh,
        show (8:ℝ)-0.0028399+72*τ+0.001-↑(8:ℕ) = -δ by unfold δ; ring, mul_right_comm]

end TwoMarked.Projection
#print axioms TwoMarked.Projection.middle_limit_of_dual

