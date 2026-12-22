import PowerSaving
import Ranges
import Ordinary
import CorollaryShort

/-! Power savings for the two unweighted label counts. If H = N^(1/12),
the cutoff in the minor range saves H^(-1/7). On a fixed congruence
family a moving short-prime cutoff ⌊H^b⌋ saves H^(-b). -/
noncomputable section
namespace TwoMarked.Power
open Filter Topology Finset Exhaust
open scoped Classical

private lemma reciprocal {H b : ℝ} {k : ℕ} (hH : 0 < H) (hk : 0 < k)
    (h : H^b ≤ 2 * (k:ℝ)) : 1 / (k:ℝ) ≤ 2 * H^(-b) := by
  rw [Real.rpow_neg hH.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact h

theorem cutoff_inv (b : ℝ) (hb : 0 < b) :
    Saves (fun N => 1 / (⌊Flags.size N ^ b⌋₊:ℝ)) := by
  have ht := (tendsto_rpow_atTop hb).comp Flags.size_tends
  refine ⟨b,2,hb,by norm_num,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    Flags.size_tends.eventually (eventually_gt_atTop 0)] with N hY hH
  let Y := ⌊Flags.size N ^ b⌋₊
  have hY' : 1 ≤ Y := Nat.le_floor (by simpa using hY)
  apply reciprocal hH hY'
  refine (Nat.lt_floor_add_one _).le.trans ?_
  exact_mod_cast (show Y+1 ≤ 2*Y by omega)

/-- A fixed congruence family has positive limiting density. The
denominator change therefore preserves any power saving. -/
theorem Saves.unit {f : ℕ → ℝ} {m : ℕ} [NeZero m]
    (hf : Saves (fun N => f N / (Nat.nthRoot 12 N:ℝ)^8)) (u : Coverage.Quad m) :
    Saves (fun N => f N / (unitFamily u N).card) := by
  obtain ⟨d,C,hd,hC,hf⟩ := hf
  have hm : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have hnorm := (tendsto_order.mp (Moving.normalized_size u)).1 (1/(m:ℝ)^4)
    (lt_mul_of_one_lt_right (by positivity) (by norm_num))
  refine ⟨d,C * (m:ℝ)^4,hd,by positivity,?_⟩
  filter_upwards [hnorm,hf,Frequency.root_atTop.eventually (eventually_ge_atTop 1),
    Flags.size_tends.eventually (eventually_gt_atTop 0)] with N hu hfN hh hH
  have hpos : 0 < (Nat.nthRoot 12 N:ℝ) := by exact_mod_cast (show 0 < Nat.nthRoot 12 N by omega)
  have hvol : (Nat.nthRoot 12 N:ℝ)^8 < ((unitFamily u N).card:ℝ) * (m:ℝ)^4 := by
    simpa only [one_mul] using (div_lt_div_iff₀ (by positivity) (pow_pos hpos 8)).mp hu
  have hcount : (0:ℝ) < (unitFamily u N).card :=
    pos_of_mul_pos_left (lt_trans (pow_pos hpos 8) hvol) (by positivity)
  rw [div_le_iff₀ hcount]
  refine ((div_le_iff₀ (pow_pos hpos 8)).mp hfN).trans ?_
  exact (mul_le_mul_of_nonneg_left hvol.le (by positivity)).trans_eq (by ring)

theorem minor :
    Saves (fun N => (((allLabels N).filter (Moving.minor N)).card:ℝ) /
      (Nat.nthRoot 12 N:ℝ)^8) := by
  refine ⟨1/7,2505984*2,by norm_num,by norm_num,?_⟩
  filter_upwards [(Ordinary.nth_root_atTop (by decide : 84 ≠ 0)).eventually (eventually_ge_atTop 3),
    Frequency.root_atTop.eventually (eventually_ge_atTop 32),
    Flags.size_tends.eventually (eventually_gt_atTop 0)] with N hk hh hH
  let K := Nat.nthRoot 84 N
  have hk' : 3 ≤ K := hk
  have hK : K^50 ≤ N := (Nat.pow_le_pow_right (by omega : 1 ≤ K) (by decide : 50 ≤ 84)).trans
    (Nat.pow_nthRoot_le (Or.inl (by decide)))
  have hcut : Flags.size N ^ ((1:ℝ)/7) ≤ 2 * (K : ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (84:ℕ) ≠ 0) (by positivity)
    rw [Flags.size, ← Real.rpow_mul (by positivity), ← Real.rpow_mul_natCast (by positivity),
      show ((1:ℝ)/12*(1/7))*↑(84:ℕ) = 1 by norm_num, Real.rpow_one]
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 84 ≠ 0) N).le.trans
      (Nat.pow_le_pow_left (by omega : K + 1 ≤ 2 * K) 84)
  have hpos : 0 < (Nat.nthRoot 12 N:ℝ) := by exact_mod_cast (show 0 < Nat.nthRoot 12 N by omega)
  rw [show (allLabels N).filter (Moving.minor N) = (allLabels N).filter (Ordinary.Tail K N)
    from filter_congr fun x _ => Ordinary.minor_iff (by decide : 84 ≠ 0) N x,
    div_le_iff₀ (pow_pos hpos 8)]
  refine (Ordinary.tail_count hk' hK hh).trans ?_
  calc
    _ = (2505984 * (1 / (K : ℝ))) * (Nat.nthRoot 12 N:ℝ)^8 := by ring
    _ ≤ (2505984 * (2 * Flags.size N ^ (-((1:ℝ)/7)))) * (Nat.nthRoot 12 N:ℝ)^8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (reciprocal hH (by omega) hcut) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem small_labels {m : ℕ} [NeZero m] (u : Coverage.Quad m) (b : ℝ) (hb : 0 < b) :
    Saves (fun N => (((unitFamily u N).filter (Comparison.Window.Small ⌊Flags.size N ^ b⌋₊ 84 N)).card:ℝ)
      / (unitFamily u N).card) := by
  apply Saves.unit (f := fun N =>
    ((unitFamily u N).filter (Comparison.Window.Small ⌊Flags.size N ^ b⌋₊ 84 N)).card)
  refine ((cutoff_inv b hb).const_mul (by norm_num : (0:ℝ) < 3240 * 2^8)).mono ?_
  have ht := (tendsto_rpow_atTop hb).comp Flags.size_tends
  filter_upwards [ht.eventually (eventually_ge_atTop 3),
    Frequency.root_atTop.eventually (eventually_ge_atTop 1)] with N hY hh
  let Y := ⌊Flags.size N ^ b⌋₊
  have hY' : 3 ≤ Y := Nat.le_floor (by simpa using hY)
  let H : ℝ := Nat.nthRoot 12 N
  have h1 : 1 ≤ H := by unfold H; exact_mod_cast hh
  have hpos : 0 < H := zero_lt_one.trans_le h1
  have hsub : unitFamily u N ⊆ allLabels N := by rw [unitFamily,filter_cut]; exact filter_subset ..
  rw [div_le_iff₀ (pow_pos hpos 8)]
  refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter
    (Comparison.Window.Small Y 84 N) hsub))).trans ((Corollary.short_count hY').trans ?_)
  calc
    _ ≤ 3240 * (2*H)^8 * (1/(Y:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith : H + 1 ≤ 2*H) 8) (by norm_num)) (by positivity)
    _ = _ := by dsimp only [H,Y]; ring

end TwoMarked.Power
#print axioms TwoMarked.Power.minor
#print axioms TwoMarked.Power.small_labels
#print axioms TwoMarked.Power.Saves.unit
#print axioms TwoMarked.Power.cutoff_inv
