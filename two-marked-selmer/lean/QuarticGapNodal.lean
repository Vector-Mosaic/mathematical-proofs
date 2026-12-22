import QuarticGapExhaust

/-! # Exact local multiplicity in centered nodal coordinates -/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit Glue NodalLift
variable {p : ℕ} [Fact p.Prime]

lemma prime_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero

lemma integral_val_norm {x : ℚ_[p]} (hx : x ≠ 0) (h : ‖x‖ ≤ 1) :
    ‖(p:ℚ_[p]) ^ x.valuation.toNat‖ = ‖x‖ := by
  rw [← zpow_natCast,Int.toNat_of_nonneg ((Padic.norm_le_one_iff_val_nonneg x).mp h),
    Padic.norm_p_zpow,Padic.norm_eq_zpow_neg_valuation hx]

def stepClass (p : ℕ) [Fact p.Prime] (i : ℕ) : LocalCoset p :=
  localClass (project (move ((p:ℚ_[p])^i) (pow_ne_zero _ (prime_ne_zero p))))

theorem step_injective (p : ℕ) [Fact p.Prime] : Function.Injective (stepClass p) := by
  intro i j h
  unfold stepClass at h
  have he := le_antisymm (move_le h.symm) (move_le h)
  rw [norm_pow,norm_pow] at he
  exact pow_right_injective₀ (norm_pos_iff.mpr (prime_ne_zero p)) Padic.norm_p_lt_one.ne he

lemma step_bound_iff {x : ℚ_[p]} (hx : x ≠ 0) (h : ‖x‖ ≤ 1) (i : ℕ) :
    ‖x‖ ≤ ‖(p:ℚ_[p]) ^ i‖ ^ 2 ↔ i ≤ x.valuation.toNat / 2 := by
  rw [← integral_val_norm hx h,norm_pow,norm_pow,← pow_mul,
    pow_le_pow_iff_right_of_lt_one₀ (norm_pos_iff.mpr (prime_ne_zero p)) Padic.norm_p_lt_one,
    Nat.le_div_iff_mul_le (by decide : 0 < 2)]

theorem centered_choices {B : Mat ℚ_[p]} (h2 : ‖(2:ℚ_[p])‖=1) (hint : LocalLift.integral B)
    (hz : B 2 0 = 0 ∧ B 1 0 = 0 ∧ B 0 2 = 0 ∧ B 0 1 = 0)
    (hpairs : PairUnits B) (hcent : ∀ i, Centered (quarticOf B i))
    (hd : ‖B 0 0‖ = ‖disc (quarticOf B 0)‖) (hn : disc (quarticOf B 0) ≠ 0) :
    choices B = stepClass p '' Set.Iic ((disc (quarticOf B 0)).valuation.toNat / 2) := by
  have hi := (hcent 0).bad.le
  ext q
  constructor
  · intro hq
    obtain ⟨t,ht,hmax,hgap,he⟩ := exhaust h2 hint hpairs hcent hq
    have hh := integral_val_norm ht hmax
    refine ⟨t.valuation.toNat,(step_bound_iff hn hi _).mp ?_,he _ _ hh⟩
    rwa [hh]
  · rintro ⟨i,hi',rfl⟩
    apply move_mem hint hz
    · rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
    · rw [hd]
      exact (step_bound_iff hn hi i).mpr hi'

/-- Exact local multiplicity, including the identity, at a centered node. -/
theorem centered_ncard {B : Mat ℚ_[p]} (h2 : ‖(2:ℚ_[p])‖=1) (hint : LocalLift.integral B)
    (hz : B 2 0 = 0 ∧ B 1 0 = 0 ∧ B 0 2 = 0 ∧ B 0 1 = 0)
    (hpairs : ‖B 0 3‖ = 1 ∧ ‖B 1 1‖ = 1 ∧ ‖B 1 2‖ = 1 ∧ ‖B 2 1‖ = 1 ∧
      ‖B 2 2‖ = 1 ∧ ‖B 3 0‖ = 1)
    (hcent : ∀ i, Centered (quarticOf B i))
    (hd : ‖B 0 0‖ = ‖disc (quarticOf B 0)‖) (hn : disc (quarticOf B 0) ≠ 0) :
    (choices B).ncard = (disc (quarticOf B 0)).valuation.toNat / 2 + 1 := by
  rw [centered_choices h2 hint hz hpairs hcent hd hn,
    Set.ncard_image_of_injective _ (step_injective p), Set.ncard_Iic_nat]

#print axioms centered_ncard
end TwoMarked.QuarticGap
