import ComponentIndex
import ComponentScale

/-! # Local colors for the integral-point repulsion argument

Two points with the same color differ by a point reducing smoothly on the
original equation. Minimality is only used on the intermediate model.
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


private theorem index_congr {E E' : WeierstrassCurve K} [WeierstrassCurve.IsIntegral O E]
    [WeierstrassCurve.IsIntegral O E'] (h : E = E') :
    (Affine.nonsingularReduction v E.toAffine).index =
      (Affine.nonsingularReduction v E'.toAffine).index := by
  subst E'
  rfl

theorem minimal_original (A B : ℤ) (hd : (short A B).Δ ≠ 0)
    [IsMinimal O (model p A B)] :
    0 < (smooth p A B).index ∧
      (smooth p A B).index ≤ max 4 (padicValNat p (short A B).Δ.natAbs) := by
  have : IsMinimal O ((1 : VariableChange K) • model p A B) := by rw [one_smul]; infer_instance
  have h := minimal_index A B hd (1 : VariableChange K) (u := (1 : O)) (by
    rw [map_one]; rfl)
  dsimp only at h
  rw [index_congr (one_smul (VariableChange K) (model p A B))] at h
  exact h

variable (p) in
theorem index_bound (A B : ℤ) (hd : (short A B).Δ ≠ 0)
    (hp : ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) :
    0 < (smooth p A B).index ∧ (smooth p A B).index ≤ colors p A B := by
  unfold colors
  split
  case isFalse h =>
    rw [smooth_eq_top _ _ h]
    simp
  obtain ⟨C, hC⟩ := (model p A B).exists_smul_eq_minimal O
  have : IsMinimal O (C • model p A B) := by rw [hC]; infer_instance
  rcases lt_or_ge (v C.u) 1 with hl | hg
  · let u : O := ⟨_, ((valuation K).mem_valuationSubring_iff _).mpr hl.le⟩
    have hu : algebraMap O K u = C.u := rfl
    obtain ⟨h₃, hu'⟩ := primitive_scale A B hp C hu hl
    rw [ite_eq_left h₃]
    obtain ⟨D, hD⟩ := integral_part (W := model p A B) C hu
    have : IsMinimal O (homothety C.u • (D.baseChange K • model p A B)) := by
      rw [hD]; infer_instance
    obtain ⟨h₁,h₂⟩ := minimal_index A B hd C hu
    rw [← index_congr hD] at h₁ h₂
    obtain ⟨hpos, hle⟩ := index_one_step (W := D.baseChange K • model p A B) hu hu' h₁
    rw [index_integral_change] at hpos hle
    have h₄ : p ^ 2 + 1 ≤ 10 := by
      have h₅ : p ^ 2 ≤ 3 ^ 2 := by gcongr
      omega
    exact ⟨hpos, hle.trans (Nat.mul_le_mul h₄ h₂)⟩
  · have := minimal_of_scale_ge_one (W := model p A B) C hg
    have ⟨hpos, hle⟩ := minimal_original (p := p) A B hd
    refine ⟨hpos, hle.trans ?_⟩
    split <;> omega

/-- A coloring on the original equation, including at the wild primes.
Equality of colors guarantees smooth reduction of the difference. -/
theorem coloring (p : ℕ) [Fact p.Prime] (A B : ℤ) (hd : (short A B).Δ ≠ 0)
    (hp : ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B)) :
    ∃ c : (model p A B).toAffine.Point → Fin (colors p A B),
      ∀ P Q, c P = c Q → P - Q ∈ smooth p A B := by
  have ⟨hpos, hle⟩ := index_bound p A B hd hp
  rw [AddSubgroup.index_eq_card] at hpos hle
  have := (Nat.card_pos_iff.mp hpos).2
  let e := Finite.equivFin ((model p A B).toAffine.Point ⧸ smooth p A B)
  refine ⟨fun P => Fin.castLE hle (e (QuotientAddGroup.mk P)), fun P Q h => ?_⟩
  exact QuotientAddGroup.eq_iff_sub_mem.mp (e.injective ((Fin.castLE_injective hle) h))

end TwoMarked.Component
