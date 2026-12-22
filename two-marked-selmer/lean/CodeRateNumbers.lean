import CodeRateBasic

/-!
# Numerical rate bounds

Use a tangent inequality for the entropy, upper rational bounds on the
thresholds, and finite log estimates with remainder from Mathlib. All
decimal expressions used in comparisons are exact rational constants.
-/

noncomputable section
namespace TwoMarked.CodeRate

open Real

lemma entropy_mono {v u : ℝ} (hv : 0 < v) (h : v ≤ u) : entropy v ≤ entropy u := by
  have hu := hv.trans_le h
  have ht := log_le_sub_one_of_pos (show 0 < (1+v)/(1+u) by positivity)
  have hs := log_le_sub_one_of_pos (show 0 < ((1+v)/(1+u))*(u/v) by positivity)
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div hu.ne' hv.ne'] at hs
  rw [log_div (by positivity) (by positivity)] at ht
  have he : (1+v)/(1+u)-1 + v * ((1+v)/(1+u)*(u/v)-1) = 0 := by
    field_simp
    ring
  have hm : v*(log (1+u) - log u) ≤ u*(log (1+u) - log u) :=
    mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (log_le_log hu (by linarith)))
  unfold entropy
  linarith only [hm, he, ht, mul_le_mul_of_nonneg_left hs hv.le]

lemma log_upper {x y : ℝ} (hx : 1 ≤ x) (n : ℕ)
    (hd : let z := (x-1)/(x+1)
          (∑ i ∈ Finset.range n, z^(2*i+1)/(2*(i:ℝ)+1)) + z^(2*n+1)/(1-z^2) < y/2) :
    log x < y := by
  have hp : 0 < x+1 := by linarith
  have h₀ := div_nonneg (sub_nonneg.mpr hx) hp.le
  have h₁ : (x-1)/(x+1) < 1 := (div_lt_one hp).mpr (by linarith)
  have ha := (log_div_le_sum_range_add h₀ h₁ n).trans_lt hd
  have hq : (1 + (x-1)/(x+1))/(1-(x-1)/(x+1)) = x := by
    rw [div_eq_iff (sub_pos.mpr h₁).ne']
    field_simp
    ring
  rw [hq] at ha
  linarith

lemma entropy_upper {x y z : ℝ} (hx : 0 < x) (n : ℕ)
    (hy : log (1+x) < y) (hz : log (1/x/2^n) < z) :
    entropy x < (1+x)*y + x*(z + n*0.6931471808) := by
  rw [log_div (by positivity) (by positivity), log_pow, log_div one_ne_zero hx.ne',
    log_one] at hz
  have h : -log x < z + n*0.6931471808 := by
    linarith only [hz, mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n)]
  unfold entropy
  linarith only [mul_lt_mul_of_pos_left hy (show 0 < 1+x by positivity),
    mul_lt_mul_of_pos_left h hx]

theorem rate_half_nat : rate (1/2) < 0.27823868 := by
  have h : threshold (1/2) ≤ 0.07735027 := by
    unfold threshold
    have hx : (1:ℝ)/1.15470054 < √(1-(1/2:ℝ)^2) :=
      (lt_sqrt (by norm_num : (0:ℝ) ≤ 1/1.15470054)).mpr (by norm_num)
    have hr := (div_lt_iff₀ (by norm_num : (0:ℝ)<1.15470054)).mp hx
    have hs : (1:ℝ)/√(1-(1/2:ℝ)^2) < 1.15470054 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hy : log (1+0.07735027) < (0.07450457279:ℝ) := by
    apply log_upper (by norm_num) 4
    norm_num [Finset.sum_range_succ]
  have hz : log (1/0.07735027/2^3) < (0.47996969:ℝ) := by
    apply log_upper (by norm_num) 6
    norm_num [Finset.sum_range_succ]
  apply (entropy_mono (threshold_pos (by norm_num) (by norm_num)) h).trans_lt
  exact (entropy_upper (by norm_num) 3 hy hz).trans (by norm_num)

theorem rate_half : rate (1/2) / log 2 < 0.4015 := by
  rw [div_lt_iff₀ (log_pos (by norm_num))]
  linarith [log_two_gt_d9, rate_half_nat]

theorem entropy_half : entropy (1/√3 - 1/2) / log 2 < 0.4015 := by
  have h : threshold (1/2) = 1/√3 - 1/2 := by
    unfold threshold
    rw [show (1:ℝ)-(1/2)^2=3/4 by norm_num, Real.sqrt_div (by norm_num),
      show √(4:ℝ)=2 by norm_num]
    ring
  rw [← h]
  exact rate_half

theorem rate_third : rate (1/3) < 0.136808 := by
  have h : threshold (1/3) ≤ 0.03033009 := by
    unfold threshold
    have hx : (1:ℝ)/1.06066018 < √(1-(1/3:ℝ)^2) :=
      (lt_sqrt (by norm_num : (0:ℝ) ≤ 1/1.06066018)).mpr (by norm_num)
    have hr := (div_lt_iff₀ (by norm_num : (0:ℝ)<1.06066018)).mp hx
    have hs : (1:ℝ)/√(1-(1/3:ℝ)^2) < 1.06066018 :=
      (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hy : log (1+0.03033009) < (0.02987923:ℝ) := by
    apply log_upper (by norm_num) 2
    norm_num [Finset.sum_range_succ]
  have hz : log (1/0.03033009/2^5) < (0.02987909:ℝ) := by
    apply log_upper (by norm_num) 2
    norm_num [Finset.sum_range_succ]
  apply (entropy_mono (threshold_pos (by norm_num) (by norm_num)) h).trans_lt
  exact (entropy_upper (by norm_num) 5 hy hz).trans (by norm_num)

theorem rate_third_with_slack :
    (rate (1/3) + 0.0001) * 0.2785 / log 2 < 0.0551 := by
  rw [div_lt_iff₀ (log_pos (by norm_num))]
  linarith [log_two_gt_d9, rate_third]

theorem class_cost :
    1 / (6*(1-rate (1/2)/log 2)) < 0.2785 := by
  rw [div_lt_iff₀ (by linarith [rate_half] : 0 < 6*(1-rate (1/2)/log 2))]
  linarith [rate_half]

theorem two_mark_cost : 2 * rate (1/2) / log 2 < 0.81 := by
  rw [div_lt_iff₀ (log_pos (by norm_num))]
  linarith [log_two_gt_d9, rate_half_nat]

#print axioms entropy_half
#print axioms rate_third_with_slack

end TwoMarked.CodeRate
