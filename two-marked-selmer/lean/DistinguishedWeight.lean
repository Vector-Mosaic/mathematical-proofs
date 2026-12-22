import DistinguishedBand

open Finset TwoMarked.Exhaust TwoMarked.Moving
open scoped Classical
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 1000000

def countM (H : ℝ) := ⌊Real.logb 2 (H^12)⌋₊ + 1
def logCost : ℝ := 1 + 12000 / Real.log 2
def weightExp (t : ℝ) := 12*0.0001 + (12-2*t)*0.2785

lemma logCost_pos : 0 < logCost := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold logCost
  positivity

variable {m M N p : ℕ} {H t K : ℝ}

lemma window_of_large (hh : 1 < H) (hL : 576*C ≤ H) : Window H (countM H) := by
  refine ⟨hh,hL,fun n hn => Nat.lt_succ_of_le (Nat.le_floor ?_)⟩
  apply monotone_pow (by norm_num : (1:ℝ) < 2)
  have hp := zero_lt_one.trans hh
  rw [Real.rpow_natCast,Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  exact hn

lemma count_le (hh : 1 < H) : (countM H:ℝ) ≤ logCost * H^(0.001:ℝ) := by
  have hp := zero_lt_one.trans hh
  have hs : 0 < H^(0.001:ℝ) := by positivity
  have he := Real.log_le_sub_one_of_pos hs
  rw [Real.log_rpow hp] at he
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn : 0 ≤ Real.logb 2 (H^12) := by
    rw [Real.logb,Real.log_pow]
    have := Real.log_pos hh
    positivity
  unfold countM
  rw [Nat.cast_add,Nat.cast_one]
  apply le_trans (add_le_add_left (Nat.floor_le hn) 1)
  rw [Real.logb,Real.log_pow,logCost,add_mul,one_mul,div_mul_eq_mul_div]
  have hl : 1 ≤ H^(0.001:ℝ) := Real.one_le_rpow hh.le (by norm_num)
  rw [add_comm]
  apply add_le_add hl
  apply div_le_div_of_nonneg_right _ h2.le
  norm_num
  linarith

lemma saving (hl : lower ≤ t) (hu : t ≤ 7/2) : exponent t + weightExp t ≤ 7.981 := by
  unfold lower at hl
  unfold exponent weightExp
  rcases max_choice (2*t-5) 0 with he|he <;> rw [he] <;> linarith

lemma gain_bound (hh : 1 < H) (hN : H^12 = (N:ℝ)) (hl : H^t ≤ (p:ℝ)) (hk : 0 < K) :
    K * (N:ℝ)^(0.0001:ℝ) * ((N:ℝ)/(p:ℝ)^2)^(0.2785:ℝ) ≤ K * H^(weightExp t) := by
  have hp := zero_lt_one.trans hh
  calc
    _ ≤ K * (N:ℝ)^(0.0001:ℝ) * ((N:ℝ)/(H^t)^2)^(0.2785:ℝ) := by gcongr
    _ = _ := by
      rw [← hN, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast_mul hp.le,
        ← Real.rpow_natCast H 12, ← Real.rpow_sub hp, ← Real.rpow_mul hp.le,
        mul_assoc, ← Real.rpow_add hp]
      congr 2
      unfold weightExp
      push_cast
      ring

def WeightBound (u : Coverage.Quad m) (N : ℕ) (W : Label → ℝ) (K : ℝ) : Prop :=
  ∀ x ∈ unitFamily u N, ∀ p : ℕ, square N x p → ¬ p ∣ (model x).c₄.natAbs →
    W x ≤ K * (N:ℝ)^(0.0001:ℝ) * ((N:ℝ)/(p:ℝ)^2)^(0.2785:ℝ)

variable {u : Coverage.Quad m} {W : Label → ℝ}

theorem Window.sum_labels (hw : Window H M) (hN : H^12 = (N:ℝ)) (hb : 288 < scale H lower)
    (hu : Witnessed u) (hk : 0 < K) (hwgt : WeightBound u N W K)
    (S : Finset Label) (hs : ∀ x ∈ S, x ∈ unitFamily u N ∧
      lower ≤ t ∧ t ≤ 7/2 ∧ portion N H t x) :
    ∑ x ∈ S, W x ≤ 3*(M:ℝ)^7 * (lead*K*H^(7.981:ℝ)) := by
  have hp := zero_lt_one.trans hw.h
  have := lead_pos
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,sum_empty]
    positivity
  obtain ⟨_,hl,ht,_⟩ := hs a ha
  have hb' : 288 < scale H t := hb.trans_le
    (Real.rpow_le_rpow_of_exponent_le hw.h.le (by linarith : lower/2-1 ≤ t/2-1))
  have hc := hw.labels hN hb' ht hu S (fun x hx => ⟨(hs x hx).1,(hs x hx).2.2.2⟩)
  calc
    _ ≤ ∑ _ ∈ S, K * H^(weightExp t) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx',_,_,p,hp,hc,hl,_⟩ := hs x hx
      exact (hwgt x hx' p hp hc).trans (gain_bound hw.h hN hl hk)
    _ = (S.card:ℝ)*(K*H^(weightExp t)) := by simp
    _ ≤ (3*(M:ℝ)^7 * (lead*H^(exponent t)))*(K*H^(weightExp t)) := by gcongr
    _ = 3*(M:ℝ)^7 * (lead*K*H^(exponent t + weightExp t)) := by rw [Real.rpow_add hp]; ring
    _ ≤ _ := by gcongr; exact hw.h.le; exact saving hl ht

theorem Window.weighted (hw : Window H M) (hN : H^12 = (N:ℝ)) (hb : 288 < scale H lower)
    (hu : Witnessed u) (hk : 0 < K) (hwgt : WeightBound u N W K) :
    total (unitFamily u) W marked N ≤ 3*(M:ℝ)^8 * (lead*K*H^(7.981:ℝ)) := by
  let S := (unitFamily u N).filter (marked N)
  have hn (x) (hx : x ∈ S) := hw.choose_band hN (mem_filter.mp hx).2
  choose! f hf hf' using hn
  change ∑ x ∈ S, W x ≤ _
  rw [← sum_fiberwise_of_maps_to hf W]
  calc
    _ ≤ ∑ _ ∈ range M, 3*(M:ℝ)^7 * (lead*K*H^(7.981:ℝ)) := by
      apply sum_le_sum
      intro n _
      apply hw.sum_labels (t:=slope H n) hN hb hu hk hwgt
      intro x hx
      obtain ⟨hx',he⟩ := mem_filter.mp hx
      subst n
      exact ⟨(mem_filter.mp hx').1,hf' x hx'⟩
    _ = _ := by simp; ring

end TwoMarked.Distinguished
