import SieveRemainder
import SieveResidueMain

/-! The missed mass in residue counting is negligible even with the
denominator of a fixed congruence class. -/
open Filter Topology Finset TwoMarked.Glue TwoMarked.Exhaust TwoMarked.Comparison
open scoped Classical
noncomputable section
namespace TwoMarked.Mask

set_option maxHeartbeats 800000
variable {K C : ℝ} {q P N : ℕ} {F : Finset Label}

def loss (q P N : ℕ) (B : Item → Orbit.Mat ℤ) (a : Item) :=
  (W q P a.1).residueRemainder 84 N (mainBody B a.1) a.2

lemma loss_eq (q P N : ℕ) (B : Item → Orbit.Mat ℤ) (a : Item) :
    loss q P N B a = if RealCount.coef (B a) ∅ = 0 ∨ far a.2 N then 1 else 0 := by
  have he : (W q P a.1).far 84 N a.2 ↔ far a.2 N := Iff.rfl
  simp only [loss,Window.residueRemainder,he,mainBody]
  split_ifs <;> simp_all

theorem Shapes.loss_bounds (A : Shapes q P F C) (τ : ℝ) (N : ℕ) :
    0 ≤ ∑ a ∈ group q P F, loss q P N A.B a ∧
    ∑ a ∈ group q P F, loss q P N A.B a ≤ ((A.discard τ N).card:ℝ) := by
  simp only [loss_eq,sum_boole]
  refine ⟨by positivity,Nat.cast_le.mpr (card_le_card ?_)⟩
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨ha,he.imp_right Or.inr⟩

theorem Shapes.discard_relative {m : ℕ} [NeZero m] (u : Coverage.Quad m)
    (s : ∀ N, Shapes q P (unitFamily u N) (orbitScale K N))
    (hk : 1 ≤ K) {τ : ℝ} (hτ : 0 < τ) (hu : τ ≤ 0.000001) :
    Tendsto (fun N => (((s N).discard τ N).card:ℝ)/((unitFamily u N).card:ℝ))
      atTop (𝓝 0) := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hm : (1 / (m:ℝ)^4 * 12) ≠ 0 := by positivity
  have ht := (Shapes.discard_volume s hk hτ hu).div (normalized_size u) hm
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hsize : Flags.size N ^ 8 = (N:ℝ)^(2/3:ℝ) := by
    rw [Flags.size,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  simp only [Pi.div_apply]
  rw [hsize,div_div_div_cancel_right₀ (by positivity)]

theorem remainder_small {m : ℕ} [NeZero m] (u : Coverage.Quad m)
    {q : ℕ} {P : ℕ → ℕ} {K : ℝ}
    (A : ∀ k N, Shapes q (P k) (unitFamily u N) (orbitScale K N))
    (hk : 1 ≤ K) (k : ℕ) :
    Tendsto (remainderMean (unitFamily u) 84 (windows q P)
      (fun i N => mainBody (A i N).B) k) atTop (𝓝 0) := by
  have hm := Shapes.discard_relative u (A k) hk (by norm_num : (0:ℝ)<0.000001) le_rfl
  have he (N : ℕ) : remainderMean (unitFamily u) 84 (windows q P)
      (fun i N => mainBody (A i N).B) k N =
      (∑ a ∈ group q (P k) (unitFamily u N), loss q (P k) N (A k N).B a) /
        ((unitFamily u N).card:ℝ) := by
    rw [group,sum_sigma]
    rfl
  refine squeeze_zero (fun N => ?_) (fun N => ?_) hm
  · rw [he]
    exact div_nonneg ((A k N).loss_bounds 0.000001 N).1 (by positivity)
  · rw [he]
    exact div_le_div_of_nonneg_right ((A k N).loss_bounds 0.000001 N).2 (by positivity)

end TwoMarked.Mask

#print axioms TwoMarked.Mask.remainder_small
