import DistinguishedLabel

open Finset TwoMarked.Exhaust TwoMarked.Moving
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 800000

def lower : ℝ := 2.16
def strip (H : ℝ) (n : ℕ) := H^lower * dy n
def slope (H : ℝ) (n : ℕ) := Real.logb H (strip H n)
def portion (N : ℕ) (H t : ℝ) (x : Label) : Prop :=
  ∃ p : ℕ, square N x p ∧ ¬ p ∣ (model x).c₄.natAbs ∧
    H^t ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2 * H^t

variable {m M N p : ℕ} {x : Label} {H t : ℝ}

lemma degree_range (hh : 1 < H) (hN : H^12 = (N:ℝ))
    (h₁ : N^9 < p^50) (h₂ : p^24 ≤ N^7) :
    H^lower ≤ (p:ℝ) ∧ (p:ℝ) ≤ H^(7/2:ℝ) := by
  have hp := zero_lt_one.trans hh
  constructor
  · apply le_of_pow_le_pow_left₀ (show 50 ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hp.le,show lower*(50:ℕ) = (↑(12*9:ℕ):ℝ) by norm_num [lower],
      Real.rpow_natCast,pow_mul,hN]
    exact_mod_cast h₁.le
  · apply le_of_pow_le_pow_left₀ (show 24 ≠ 0 by decide) (by positivity)
    rw [← Real.rpow_mul_natCast hp.le,show (7/2:ℝ)*(24:ℕ) = (↑(12*7:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,pow_mul,hN]
    exact_mod_cast h₂

lemma Window.choose_band (hw : Window H M) (hN : H^12 = (N:ℝ)) (h : marked N x) :
    ∃ n ∈ range M, lower ≤ slope H n ∧ slope H n ≤ 7/2 ∧ portion N H (slope H n) x := by
  obtain ⟨p,hp,hc,h₁,h₂⟩ := h
  obtain ⟨hl,hu⟩ := degree_range hw.h hN h₁ h₂
  have HH := zero_lt_one.trans hw.h
  have ht : 0 < H^lower := by positivity
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div ht).mpr hl) (by norm_num : (1:ℝ)<2)
  rw [pow_succ] at hn'
  have hh : strip H n ≤ (p:ℝ) := by
    rw [strip,mul_comm]
    exact (le_div_iff₀ ht).mp hn
  have hh' : (p:ℝ) ≤ 2*strip H n := by
    apply ((div_lt_iff₀ ht).mp hn').le.trans_eq
    unfold strip dy
    ring
  have hj : 1 ≤ H^lower := Real.one_le_rpow hw.h.le (by norm_num [lower])
  have hx : H^(7/2:ℝ) ≤ H^12 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hw.h.le (by norm_num)
  have hq : dy n ≤ strip H n := le_mul_of_one_le_left (dy_pos _).le hj
  have he : H^(slope H n) = strip H n :=
    Real.rpow_logb HH hw.h.ne' ((dy_pos n).trans_le hq)
  refine ⟨n,mem_range.mpr (hw.room _ (hq.trans (hh.trans (hu.trans hx)))),
    monotone_pow hw.h ?_,monotone_pow hw.h ?_,p,hp,hc,?_,?_⟩
  · rw [he]
    exact le_mul_of_one_le_right ht.le (dy_one n)
  · rw [he]
    exact hh.trans hu
  · rwa [he]
  · rwa [he]

lemma root_sq (hp : 0 < H) : (root H)^2 = H := by
  unfold root
  rw [← Real.rpow_mul_natCast hp.le]
  norm_num

lemma build_zone (hh : 1 < H) (hb : 288 < scale H t)
    (hl : H^t ≤ (p:ℝ)) (hu : (p:ℝ) ≤ 2*H^t) :
    Zone (Real.sqrt (p:ℝ)) (root H) (scale H t) ∧ 3 < p ∧ 2*(root H)^4 < (p:ℝ) := by
  have hp := zero_lt_one.trans hh
  have hpos : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hl
  have e : (scale H t * H)^2 = H^t := by
    unfold scale
    rw [Real.rpow_sub_one hp.ne',div_mul_cancel₀ _ hp.ne',← Real.rpow_mul_natCast hp.le]
    norm_num
  have hs : 0 < scale H t := by linarith
  have hp' := Real.sq_sqrt hpos.le
  have hm : 288 < scale H t * H := hb.trans_le (le_mul_of_one_le_right hs.le hh.le)
  have hq : (3:ℝ) < p := by nlinarith [sq_nonneg (scale H t * H - 288)]
  refine ⟨⟨root_one hh.le,hb,Real.sqrt_pos.mpr hpos,?_,?_⟩,by exact_mod_cast hq,?_⟩
  · rw [root_sq hp,le_div_iff₀ hp]
    apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (by positivity)
    rwa [hp',e]
  · rw [root_sq hp,div_le_iff₀ hp]
    apply le_of_pow_le_pow_left₀ (show 2 ≠ 0 by decide) (by positivity)
    rw [hp',mul_assoc,mul_pow,e]
    linarith
  · rw [show 4 = 2*2 by rfl,pow_mul,root_sq hp]
    apply lt_of_lt_of_le _ hl
    rw [← e,mul_pow]
    exact mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos hp)

theorem Window.labels (hw : Window H M) (hN : H^12 = (N:ℝ)) (hb : 288 < scale H t)
    (ht : t ≤ 7/2) {u : Coverage.Quad m} (hu : Witnessed u)
    (S : Finset Label) (hs : ∀ x ∈ S, x ∈ unitFamily u N ∧ portion N H t x) :
    (S.card:ℝ) ≤ 3*(M:ℝ)^7 * (lead * H^(exponent t)) := by
  apply hw.count ht hb
  intro x hx
  obtain ⟨hx',p,hp,hc,hl,ht'⟩ := hs x hx
  obtain ⟨Z,h3,hp'⟩ := build_zone hw.h hb hl ht'
  have hR : (root H)^24 = (N:ℝ) := by
    rw [show 24 = 2*12 by rfl,pow_mul,root_sq (zero_lt_one.trans hw.h),hN]
  exact prepare_label hu hx' hR Z (Real.sq_sqrt (by positivity)) h3 hp' hp hc

end TwoMarked.Distinguished
