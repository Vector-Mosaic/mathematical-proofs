import SieveRemainderBase

/-! The short-prime exceptional contribution away from the shape tail. -/
open Filter Topology Finset TwoMarked.Glue TwoMarked.Orbit TwoMarked.Flags
open scoped Classical
noncomputable section
namespace TwoMarked.Mask.Shapes

set_option maxHeartbeats 1000000
variable {q P N : ℕ} {F : ℕ → Finset Label} {τ K : ℝ}

lemma floors {H U : ℝ} (hh : 1 ≤ H) (hu : 1 ≤ U) :
    (⌊U⌋₊:ℝ)^16 / (⌊H⌋₊:ℝ) + (⌊U⌋₊:ℝ)^15 ≤ 2*U^16/H + U^15 := by
  have hp := zero_lt_one.trans_le hh
  have hm : 1 ≤ (⌊H⌋₊:ℝ) := by exact_mod_cast Nat.floor_pos.mpr hh
  have hm' := zero_lt_one.trans_le hm
  have hv := Nat.floor_le (zero_le_one.trans hu)
  apply add_le_add _ (pow_le_pow_left₀ (by positivity) hv 15)
  apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hv 16) hm'.le).trans
  rw [div_le_div_iff₀ hm' hp,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.lt_floor_add_one H]) (by positivity)

theorem bad_power (K τ : ℝ) (hH : 1 ≤ Flags.size N) :
    (2*(Moving.radius K τ N)^16/(Flags.size N)^((1:ℝ)/7) + (Moving.radius K τ N)^15) /
      (Flags.size N)^8 =
        2*K^16 * (Flags.size N)^(-(1/7-64*τ)) + K^15 * (Flags.size N)^(-(1/2-60*τ)) := by
  let H := Flags.size N
  have hp : 0 < H := zero_lt_one.trans_le hH
  have e1 : (H^((1:ℝ)/2+4*τ))^16/H^((1:ℝ)/7)/H^8 = H^(-(1/7-64*τ)) := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast H 8,← Real.rpow_sub hp,
      ← Real.rpow_sub hp]
    congr 1
    push_cast
    ring
  have e2 : (H^((1:ℝ)/2+4*τ))^15/H^8 = H^(-(1/2-60*τ)) := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast H 8,← Real.rpow_sub hp]
    congr 1
    push_cast
    ring
  unfold Moving.radius
  rw [← e1,← e2,mul_pow,mul_pow]
  unfold H
  ring

theorem bad_small (s : ∀ N, Shapes q P (F N) (orbitScale K N)) (hk : 1 ≤ K)
    (hτ : 0 ≤ τ) (hu : τ ≤ 0.000001) :
    Tendsto (fun N => (((s N).bad τ N).card:ℝ)/(Flags.size N)^8) atTop (𝓝 0) := by
  obtain ⟨A,hA,hg⟩ := GeometricSieve.exceptional_sieve
  have h₁ := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1/7-64*τ)).comp size_tends).const_mul
    (2*K^16)
  have h₂ := ((tendsto_rpow_neg_atTop (by linarith : 0 < 1/2-60*τ)).comp size_tends).const_mul
    (K^15)
  have h := (h₁.add h₂).const_mul A
  simp only [mul_zero,zero_add,Function.comp_def] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
  filter_upwards [size_tends.eventually (eventually_ge_atTop (1:ℝ))] with N hn
  have hw : 1 ≤ Moving.radius K τ N :=
    one_le_mul_of_one_le_of_one_le hk (Real.one_le_rpow hn (by linarith))
  have hb := Real.one_le_rpow hn (by norm_num : (0:ℝ) ≤ 1/7)
  have hs := hg _ _ (Nat.floor_pos.mpr hw) (Nat.floor_pos.mpr hb)
    (((s N).bad τ N).image (s N).B) ((s N).bad_image hn hτ)
  have hin : Set.InjOn (s N).B ((s N).bad τ N) :=
    (s N).injective.mono (filter_subset _ _)
  rw [card_image_of_injOn hin] at hs
  have hl := hs.trans (mul_le_mul_of_nonneg_left (floors hb hw) hA.le)
  apply (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (Flags.size N)^8)).trans_eq
  rw [mul_div_assoc,bad_power K τ hn]

end TwoMarked.Mask.Shapes
