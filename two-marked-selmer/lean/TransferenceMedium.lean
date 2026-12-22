import TransferenceSmall

/-! # The medium-prime estimate from opposite representatives -/

namespace TwoMarked.Orbit

open Finset TwoMarked.Flags TwoMarked.Pencil Filter Topology
open scoped Classical

attribute [local irreducible] endpointDisc

/-- Split off the small discriminants before applying the endpoint
estimate. The explicit z = β/100 makes both power savings uniform.
Only the large-discriminant part needs opposite representatives. -/
theorem medium_count (P : Finset ℕ) (E : Finset (Mat ℤ)) {H C I β τ : ℝ}
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hi : 0 ≤ I)
    (hβ : 0 < β) (hβ' : β ≤ 1.499) (hτ : 0 ≤ τ) (hcost : 128 * τ ≤ β/17988)
    (hP : ∀ p ∈ P, H^β ≤ p ∧ (p : ℝ) ≤ H^((1499 : ℝ)/1000))
    (hI : Incidence1499 P balancedFlags H β I)
    (hk : 2 * pairConstant C ≤ H^(β/100 - (β/100/4+24*τ)))
    (hb : ∀ B ∈ E, ∀ i j, |(B i j : ℝ)| ≤ C * H^((1 : ℝ)/2+4*τ))
    (he : ∀ B ∈ E, H^(12-β/100) ≤ |endpointDisc B| →
      HasOpposite P B (C * H^((1 : ℝ)/2+4*τ))) :
    (E.card : ℝ) / H^8 ≤
      (72 * (5*C)^15 + transferenceConstant C I) * H^(-β/35976) := by
  let small (B : Mat ℤ) := |endpointDisc B| < H^(12-β/100)
  let S := E.filter small
  let G := E.filter (fun B => ¬ small B)
  have hs : (S.card : ℝ) / H^8 ≤ 72 * (5*C)^15 * H^(-β/35976) := by
    refine (small_height S hC hH hτ (by linarith : β/100 ≤ 12)
      (fun B hB => hb B (mem_filter.mp hB).1)
      (fun B hB => (mem_filter.mp hB).2)).trans ?_
    have hc : 0 < C := by linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hΔ (B) (hB : B ∈ G) : H^(12-β/100) ≤ |endpointDisc B| :=
    le_of_not_gt (mem_filter.mp hB).2
  have hg := opposite_count1499 P G hH hC hi hβ hτ hcost hP hI hk
    (fun B hB => hb B (mem_filter.mp hB).1) hΔ
    (fun B hB => he B (mem_filter.mp hB).1 (hΔ B hB))
  have heq : E.card = S.card + G.card := (card_filter_add_card_filter_not small).symm
  rw [heq, Nat.cast_add, add_div, add_mul]
  exact add_le_add hs hg

theorem medium_limit (P : ℝ → Finset ℕ) (E : ℝ → Finset (Mat ℤ)) {C I β τ : ℝ}
    (hC : 1 ≤ C) (hi : 0 ≤ I) (hβ : 0 < β) (hβ' : β ≤ 1.499)
    (hτ : 0 ≤ τ) (hcost : 128 * τ ≤ β/17988)
    (hP : ∀ᶠ H in atTop, ∀ p ∈ P H, H^β ≤ p ∧ (p : ℝ) ≤ H^((1499 : ℝ)/1000))
    (hI : ∀ᶠ H in atTop, Incidence1499 (P H) balancedFlags H β I)
    (hb : ∀ᶠ H in atTop, ∀ B ∈ E H, ∀ i j, |(B i j : ℝ)| ≤ C * H^((1 : ℝ)/2+4*τ))
    (he : ∀ᶠ H in atTop, ∀ B ∈ E H, H^(12-β/100) ≤ |endpointDisc B| →
      HasOpposite (P H) B (C * H^((1 : ℝ)/2+4*τ))) :
    Tendsto (fun H : ℝ => ((E H).card : ℝ) / H^8) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by positivity : 0 < β/35976)).const_mul
    (72 * (5*C)^15 + transferenceConstant C I)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ h
  have hp : 0 < β/100 - (β/100/4+24*τ) := by linarith
  have hk := (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (2 * pairConstant C))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hP, hI, hk, hb, he] with H hH hP' hI' hk' hb' he'
  simpa only [neg_div] using
    medium_count (P H) (E H) hH hC hi hβ hβ' hτ hcost hP' hI' hk' hb' he'

end TwoMarked.Orbit

#print axioms TwoMarked.Orbit.medium_limit

