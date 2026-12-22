import DistinguishedFibre

open Finset
noncomputable section
namespace TwoMarked.Distinguished

set_option maxHeartbeats 1200000
variable {H t x y z : ℝ} {q : Shape}

def root (H : ℝ) := H ^ (1/2:ℝ)
def scale (H t : ℝ) := H ^ (t/2-1)
def exponent (t : ℝ) := 8-t+max (2*t-5) 0
def lead := 8*(9*288^2)*(sliceConstant loss*(2*288*C)^4)*(1+576*C)^8

lemma lead_pos : 0 < lead := by
  have := slice_pos
  have := C_pos
  unfold lead
  positivity

lemma monotone_pow (hH : 1 < H) {x y : ℝ} (he : H^x ≤ H^y) : x ≤ y := by
  by_contra! hn
  exact (not_lt.mpr he) (Real.rpow_lt_rpow_of_exponent_lt hH hn)

lemma to_exp (hH : 1 < H) {s : ℝ} (hs : 1 ≤ s) (hr : s ≤ root H) :
    ∃ x ∈ Set.Icc (0:ℝ) (1/2), s = H^x := by
  have hp := zero_lt_one.trans hH
  have eq := Real.rpow_logb hp hH.ne' (zero_lt_one.trans_le hs)
  refine ⟨Real.logb H s,⟨monotone_pow hH ?_,monotone_pow hH ?_⟩,eq.symm⟩
  · rw [Real.rpow_zero,eq]
    exact hs
  · rw [eq]
    exact hr

def flipIndex (i : Index) : Index := (!i.1,!i.2.1,!i.2.2)
def rev : Index ≃ Index := ⟨flipIndex,flipIndex,fun _ => by simp [flipIndex],
  fun _ => by simp [flipIndex]⟩

lemma factor_rev (hH : 0 < H) (x y z : ℝ) (i : Index) :
    factor (H^x) (H^y) (H^z) (rev i) = (H^(expo i x y z))⁻¹ := by
  have h (x : ℝ) (b : Bool) : Col.wt (H^x) (!b) = (H^(pm b x))⁻¹ := by
    cases b <;> simp [Col.wt,pm,Real.rpow_neg hH.le]
  simp only [factor,rev,Equiv.coe_fn_mk,flipIndex,h,expo,Real.rpow_add hH]
  ring

lemma root_one (hH : 1 ≤ H) : 1 ≤ root H := Real.one_le_rpow hH (by norm_num)

theorem power_lifts (hH : 1 < H) (ht : t ≤ 7/2) (hh : 288 < scale H t)
    (hx : x ∈ Set.Icc (0:ℝ) (1/2)) (hy : y ∈ Set.Icc (0:ℝ) (1/2))
    (hz : z ∈ Set.Icc (0:ℝ) (1/2)) (hs : q.s = H^x) (hu : q.t = H^y) (hr : q.r = H^z) :
    ∏ e, (1+2*(width (root H) q.s q.t q.r e)/base (scale H t)) ≤
      (1+576*C)^8 * H^(liftExponent x y z t) := by
  have hp := zero_lt_one.trans hH
  have := C_pos
  rw [← rev.prod_comp (fun e => 1+2*(width (root H) q.s q.t q.r e)/base (scale H t))]
  refine unsorted_product (fun i => width (root H) q.s q.t q.r (rev i)) hx hy hz ht hH.le
    (by positivity) (base_pos hh) (fun i => widths_nonneg q (root_one hH.le) _) ?_
  intro i
  unfold width base root scale
  rw [hs,hu,hr,factor_rev hp, show (3-t)/2 = 1/2-(t/2-1) by ring,
    Real.rpow_add hp,Real.rpow_sub hp (1/2) (t/2-1)]
  apply le_of_eq
  field_simp
  ring

theorem pow_max (hH : 1 ≤ H) (x y : ℝ) :
    max (H^x) (H^y) = H^(max x y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (Real.rpow_le_rpow_of_exponent_le hH h)]
  · rw [max_eq_left h,max_eq_left (Real.rpow_le_rpow_of_exponent_le hH h)]

lemma grow (hH : 0 < H) (x y z t : ℝ) :
    scale H t ^2 * (scale H t * root H)^4 * H^(liftExponent x y z t) =
      H^(exponent t) * (H^x*H^y*H^z) * H^(max x (max y z)) := by
  unfold scale root liftExponent exponent
  rw [← Real.rpow_add hH,← Real.rpow_mul_natCast hH.le,← Real.rpow_mul_natCast hH.le]
  simp only [← Real.rpow_add hH]
  congr 1
  push_cast
  ring

theorem cost_power (hH : 1 < H) (ht : t ≤ 7/2) (hh : 288 < scale H t)
    (hq : q.Compatible (root H) (scale H t)) :
    8*cost q (root H) (scale H t) ≤ (lead * H^(exponent t)) * q.mass := by
  obtain ⟨x,hx,hs⟩ := to_exp hH (dy_one _) hq.2.1
  obtain ⟨y,hy,hu⟩ := to_exp hH (dy_one _) hq.2.2.1
  obtain ⟨z,hz,hr⟩ := to_exp hH (dy_one _) hq.2.2.2.1
  have hp := zero_lt_one.trans hH
  have h₀ : 0 < q.s := dy_pos _
  have h₁ : 0 < q.t := dy_pos _
  have h₂ : 0 < q.r := dy_pos _
  have := slice_pos
  unfold cost
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (power_lifts hH ht hh hx hy hz hs hu hr) (by positivity))
    (by positivity))
  have eg := grow hp x y z t
  rw [← pow_max hH.le,← pow_max hH.le,← hs,← hu,← hr] at eg
  have hn : 0 < max q.s (max q.t q.r) := h₀.trans_le (le_max_left _ _)
  apply le_of_eq
  calc
    _ = lead * (scale H t ^2 * (scale H t * root H)^4 * H^(liftExponent x y z t)) *
        (q.s*q.t*q.r) / max q.s (max q.t q.r) := by unfold lead wide top; ring
    _ = _ := by rw [eg]; unfold Shape.mass; field_simp; rfl

end TwoMarked.Distinguished
