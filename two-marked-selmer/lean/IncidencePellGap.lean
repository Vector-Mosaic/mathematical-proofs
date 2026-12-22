import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# An elementary gap for Pell equations

Put T = xu − dyv, B = yu − xv for points (x,y),(u,v) of norm n.
When n divides T write T = an. If d is positive, the equations
  n ((x+y) − a(u+v)) = (u+dv)B,
  n ((u+v) − a(x+y)) = −(x+dy)B
force a gap of at least two in the coordinate sum unless a² = 1.
For negative d the norm identity alone gives a² ≤ 1.

Using absolute coordinates in each orthant avoids number fields,
a separate argument for squares, and any choice of fundamental unit.
-/

namespace TwoMarked.Incidence.Pell

private theorem positive_sum {d n x y : ℤ} (hn : n ≠ 0) (h : x^2 - d*y^2 = n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 < x+y := by
  by_contra! he
  rw [show x = 0 by omega, show y = 0 by omega] at h
  simp at h
  exact hn h.symm

private theorem separation {x y a : ℤ} (h : (x-a*y)*(y-a*x) ≤ 0)
    (hx : 0 < x) (hy : 0 < y) (hu : x < 2*y) (hv : y < 2*x) : a^2 ≤ 1 := by
  have hl : -1 ≤ a := by
    by_contra! ha
    have hx' := mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) hx.le
    have hy' := mul_nonpos_of_nonpos_of_nonneg (show a ≤ 0 by omega) hy.le
    exact (not_lt_of_ge h) (mul_pos (by omega) (by omega))
  have hr : a ≤ 1 := by
    by_contra! ha
    have hx' := mul_le_mul_of_nonneg_right (show 2 ≤ a by omega) hx.le
    have hy' := mul_le_mul_of_nonneg_right (show 2 ≤ a by omega) hy.le
    exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (by omega) (by omega))
  nlinarith only [mul_nonneg (show 0 ≤ a+1 by omega) (show 0 ≤ 1-a by omega)]

private theorem definite {d x y u v : ℤ} (hd : d < 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hxy : 0 < x+y) (huv : 0 < u+v) (hz : x = 0 ↔ u = 0) :
    0 < x*u - d*y*v := by
  by_cases he : x = 0
  · have h := hz.mp he
    have : 0 < y := by omega
    have : 0 < v := by omega
    rw [he, zero_mul,zero_sub,← neg_mul,← neg_mul]
    exact mul_pos (mul_pos (neg_pos.mpr hd) (by omega)) (by omega)
  · have h := mt hz.mpr he
    exact sub_pos.mpr (lt_of_le_of_lt
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd.le hy) hv)
      (mul_pos (by omega) (by omega)))

theorem gap {d n x y u v : ℤ} (hd : d ≠ 0) (hn : n ≠ 0)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hxy : x^2 - d*y^2 = n) (huv : u^2 - d*v^2 = n)
    (hz : x = 0 ↔ u = 0) (ht : n ∣ x*u - d*y*v)
    (h₁ : x+y < 2*(u+v)) (h₂ : u+v < 2*(x+y)) : x = u ∧ y = v := by
  have hp := positive_sum hn hxy hx hy
  have hq := positive_sum hn huv hu hv
  obtain ⟨a,ha⟩ := ht
  let b := y*u-x*v
  have h₀ : n^2 * (a^2 - 1) = d*b^2 := by
    rw [mul_sub, ← mul_pow, ← ha]
    unfold b
    linear_combination (u^2-d*v^2)*hxy + n*huv
  have hsq : a^2 = 1 := by
    rcases lt_or_gt_of_ne hd with hl | hr
    · have ht' := definite hl hx hy hu hv hp hq hz
      have ha' : a ≠ 0 := by intro he; rw [he,mul_zero] at ha; exact ht'.ne' ha
      have haa := sq_pos_of_ne_zero ha'
      have hle : a^2 - 1 ≤ 0 := nonpos_of_mul_nonpos_right
        (h₀.trans_le (mul_nonpos_of_nonpos_of_nonneg hl.le (sq_nonneg _))) (sq_pos_of_ne_zero hn)
      omega
    · have hle : 0 ≤ a^2 - 1 := nonneg_of_mul_nonneg_right
        ((mul_nonneg hr.le (sq_nonneg _)).trans h₀.symm.le) (sq_pos_of_ne_zero hn)
      have hleft : n * (x+y - a*(u+v)) = (u+d*v)*b := by
        unfold b
        linear_combination (u+v)*ha - (x+y)*huv
      have hright : n * (u+v - a*(x+y)) = -((x+d*y)*b) := by
        unfold b
        linear_combination (x+y)*ha - (u+v)*hxy
      have hprod : (x+y-a*(u+v))*(u+v-a*(x+y)) ≤ 0 := by
        apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero hn)
        rw [sq,mul_mul_mul_comm,hleft,hright,mul_neg,mul_mul_mul_comm]
        exact neg_nonpos.mpr (mul_nonneg (by positivity) (mul_self_nonneg _))
      exact le_antisymm (separation hprod hp hq h₁ h₂) (by omega)
  rw [hsq,sub_self,mul_zero] at h₀
  have hb : b = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h₀.symm).resolve_left hd)
  have hxx : x = a*u := by
    apply mul_left_cancel₀ hn
    unfold b at hb
    linear_combination u*ha - x*huv + d*v*hb
  have hyy : y = a*v := by
    apply mul_left_cancel₀ hn
    unfold b at hb
    linear_combination v*ha - y*huv + u*hb
  have hpos : 0 < a := by
    apply pos_of_mul_pos_left _ hq.le
    rwa [mul_add,← hxx,← hyy]
  have hae : a = 1 := by nlinarith
  simpa [hae] using And.intro hxx hyy

end TwoMarked.Incidence.Pell

