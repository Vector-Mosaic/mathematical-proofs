import FrequencyHex
import Singular

/-! # The labelled height volume

A fibre in the linear coefficient b loses at most four labels to singularity.
The shift by a fixed c in the root parameter preserves the leading constant. -/

noncomputable section
open Finset Filter Topology
namespace TwoMarked.Frequency

/-- The exact number of (a,r,s) rows in the H-box. -/
def rows (H : ℕ) : ℕ := (2 * H + 1) * (3 * H^2 * (H^2+1) + 1)

/-- A direct count on the raw box, retaining the ordered marks. -/
theorem singular_count (H : ℕ) :
    ((raw H).filter (fun x => (model x).Δ = 0)).card ≤ rows H * 4 := by
  rw [card_filter, raw, sum_product]
  have hrow : ∀ a : ℤ, ∑ y ∈ (box (H^3) ×ˢ hex (H^2)),
      (if (model (a,y)).Δ = 0 then 1 else 0 : ℕ) ≤ (hex (H^2)).card * 4 := by
    intro a
    rw [sum_product, sum_comm]
    apply le_trans (sum_le_card_nsmul _ _ 4 ?_) (by simp)
    intro rs _
    rw [← card_filter]
    exact Singular.card_bound a rs.1 rs.2 _
  have h := sum_le_card_nsmul (box H) _ _ (fun a _ => hrow a)
  simpa only [rows, card_box, card_hex, smul_eq_mul, mul_assoc] using h

theorem card_raw_le (H : ℕ) :
    (raw H).card ≤ (family H).card + rows H * 4 := by
  have e : (raw H).filter (fun x => ¬ (model x).Δ = 0) = family H := by
    ext x
    simp only [mem_filter, mem_raw, mem_family, and_assoc, ne_eq]
  have h := card_filter_add_card_filter_not (s := raw H) (fun x => (model x).Δ = 0)
  rw [e] at h
  have := singular_count H
  omega

theorem root_atTop : Tendsto (Nat.nthRoot 12) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (k^12)] with n hn
  exact (Nat.le_nthRoot_iff (by decide)).mpr hn

private theorem inv_lim : Tendsto (fun H : ℕ => (H : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

theorem raw_limit (c : ℕ) :
    Tendsto (fun H : ℕ => ((raw (H+c)).card : ℝ) / (H : ℝ)^8) atTop (𝓝 12) := by
  let v : ℝ → ℝ := fun x =>
    (2*(1+c*x)+x) * ((2*(1+c*x)^3+x^3) *
       (3*(1+c*x)^2*((1+c*x)^2+x^2)+x^4))
  have ht := (show Continuous v from by unfold v; fun_prop).tendsto 0 |>.comp inv_lim
  have hz : v 0 = 12 := by norm_num [v]
  rw [hz] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with H hH
  simp only [Function.comp_apply, card_raw, v]
  push_cast
  have hn : (H : ℝ) ≠ 0 := by positivity
  field_simp

theorem omitted_limit :
    Tendsto (fun H : ℕ => (rows H * 4 : ℝ) / (H : ℝ)^8) atTop (𝓝 0) := by
  let v : ℝ → ℝ := fun x => (2+x)*(3*(1+x^2)+x^4)*4*x^3
  have ht := (show Continuous v from by unfold v; fun_prop).tendsto 0 |>.comp inv_lim
  have hz : v 0 = 0 := by norm_num [v]
  rw [hz] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with H hH
  simp only [Function.comp_apply, rows, v]
  push_cast
  have hn : (H : ℝ) ≠ 0 := by positivity
  field_simp

theorem shifted_limit (c : ℕ) :
    Tendsto (fun N : ℕ => ((raw (Nat.nthRoot 12 N+c)).card : ℝ) /
          (Nat.nthRoot 12 N : ℝ)^8) atTop (𝓝 12) :=
  (raw_limit c).comp root_atTop

theorem tendsto_volume :
    Tendsto (fun N => ((below Set.univ N).card : ℝ) / (Nat.nthRoot 12 N : ℝ)^8)
      atTop (𝓝 12) := by
  have hlo := ((raw_limit 0).sub omitted_limit).comp root_atTop
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (shifted_limit 1) ?_ ?_
  · refine Eventually.of_forall fun N => ?_
    simp only [Function.comp_apply, add_zero, ← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (card_raw_le _).trans
      (Nat.add_le_add_right (card_le_card (family_subset_below N)) _)
  · refine Eventually.of_forall fun N => ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (below_subset_raw N))
      (by positivity)

theorem family_eq_below (H : ℕ) : family H = below Set.univ (H^12) := by
  ext x
  simp only [mem_height, mem_below, Set.mem_univ, true_and]

theorem tendsto_family :
    Tendsto (fun H : ℕ => ((family H).card : ℝ) / (H : ℝ)^8)
      atTop (𝓝 12) := by
  have ht := tendsto_volume.comp (tendsto_atTop_mono (fun H : ℕ =>
    Nat.le_self_pow (show 12 ≠ 0 by decide) H) tendsto_id)
  simpa only [Function.comp_def, Nat.nthRoot_pow (show 12 ≠ 0 by decide), family_eq_below]
    using ht

private lemma pow23 (H : ℕ) : ((H : ℝ)^12) ^ (2/3 : ℝ) = (H : ℝ)^8 := by
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num

/-- The count has scale N^(2/3) at the exact integer cutoff N, even when
N is not a twelfth power. -/
theorem tendsto_denominator :
    Tendsto (fun N : ℕ => ((below Set.univ N).card : ℝ) / (N : ℝ)^(2/3 : ℝ))
      atTop (𝓝 12) := by
  have hv : Tendsto (fun N : ℕ => (N : ℝ)^(2/3 : ℝ) / (Nat.nthRoot 12 N : ℝ)^8)
      atTop (𝓝 1) := by
    have hi := ((inv_lim.const_add 1).pow 8).comp root_atTop
    norm_num at hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
    · filter_upwards [root_atTop.eventually (eventually_gt_atTop 0)] with N hN
      rw [le_div_iff₀ (by positivity), one_mul, ← pow23]
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast Nat.pow_nthRoot_le (n := 12) (a := N) (Or.inl (by decide)))
        (by norm_num)
    · filter_upwards [root_atTop.eventually (eventually_gt_atTop 0)] with N hN
      have e : (1 + (Nat.nthRoot 12 N : ℝ)⁻¹)^8 =
          ((↑(Nat.nthRoot 12 N+1) : ℝ)^12)^(2/3 : ℝ) / (Nat.nthRoot 12 N : ℝ)^8 := by
        rw [pow23, Nat.cast_add, Nat.cast_one, ← div_pow, add_div, div_self (by positivity), one_div]
      simp only [Function.comp_apply, e]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      exact_mod_cast (Nat.lt_pow_nthRoot_add_one (show 12 ≠ 0 by decide) N).le
  have ht := tendsto_volume.div hv (by norm_num)
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [root_atTop.eventually (eventually_gt_atTop 0)] with N hN
  have hpos : (Nat.nthRoot 12 N : ℝ) ^ 8 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')
  exact div_div_div_cancel_right₀ hpos _ _

end TwoMarked.Frequency

#print axioms TwoMarked.Frequency.tendsto_volume
#print axioms TwoMarked.Frequency.tendsto_denominator
