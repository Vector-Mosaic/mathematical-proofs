import Mathlib

/-! # Binary affine conics and norm equations

Choose an integral shear from three possibilities. It leaves the
determinant and the critical numerator unchanged. Completing the two
squares then gives an injection with no division or congruence loss. -/

namespace TwoMarked.Incidence.Conic

def lead (a b c t : ℤ) := a + 2*b*t + c*t^2

theorem pivot (a b c : ℤ) (hn : a*c-b^2 ≠ 0) :
    ∃ t : ℤ, |t| ≤ 1 ∧ lead a b c t ≠ 0 := by
  by_contra! h
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h (-1) (by decide)
  norm_num [lead] at h₀ h₁ h₂
  have hb : b = 0 := by linarith
  exact hn (by rw [hb,h₀]; ring)

def critical (a b c d e f : ℤ) := 4*(a*c-b^2)*f - c*d^2 + 2*b*d*e - a*e^2

def shift (t : ℤ) (x : ℤ × ℤ) := x.2-t*x.1

def encode (a b c d e t : ℤ) (x : ℤ × ℤ) : ℤ × ℤ :=
  (2*(a*c-b^2)*shift t x + lead a b c t * e - (b+c*t)*(d+e*t),
    2*lead a b c t*x.1 + 2*(b+c*t)*shift t x + (d+e*t))

variable {a b c d e f t : ℤ} {x y : ℤ × ℤ}

theorem norm_equation (h : a*x.1^2+2*b*x.1*x.2+c*x.2^2+d*x.1+e*x.2+f = 0) :
    (encode a b c d e t x).1 ^ 2 - (-(a*c-b^2)) * (encode a b c d e t x).2 ^ 2 =
      -(lead a b c t) * critical a b c d e f := by
  simp only [encode,critical,lead,shift]
  linear_combination 4*(a*c-b^2)*(a+2*b*t+c*t^2)*h

theorem encode_inj (d e : ℤ) (hn : a*c-b^2 ≠ 0) (hl : lead a b c t ≠ 0) :
    Function.Injective (encode a b c d e t) := by
  intro x y hh
  simp only [encode,Prod.mk.injEq] at hh
  obtain ⟨h₁,h₂⟩ := hh
  have hs : shift t x = shift t y := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2:ℤ) ≠ 0 by decide) hn)
    linear_combination h₁
  rw [hs] at h₂
  have hx : x.1 = y.1 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2:ℤ) ≠ 0 by decide) hl)
    linear_combination h₂
  rw [shift,shift,hx] at hs
  exact Prod.ext hx (sub_left_inj.mp hs)

open Finset

private theorem pair (hx : a*x.1^2+2*b*x.1*x.2+c*x.2^2+d*x.1+e*x.2+f = 0)
    (hy : a*y.1^2+2*b*y.1*y.2+c*y.2^2+d*y.1+e*y.2+f = 0)
    (h : x ≠ y) (hs : x.2 = y.2) : a*(x.1+y.1) + 2*b*x.2 + d = 0 := by
  have hn : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr fun he => h (Prod.ext he hs)
  apply mul_left_cancel₀ hn
  rw [← hs] at hy
  linear_combination hx - hy

theorem crude (a b c d e f : ℤ) (h : a*c-b^2 ≠ 0) (X Y : Finset ℤ)
    (S : Finset (ℤ × ℤ))
    (hs : ∀ x ∈ S, x.1 ∈ X ∧ x.2 ∈ Y ∧
      a*x.1^2+2*b*x.1*x.2+c*x.2^2+d*x.1+e*x.2+f = 0) :
    S.card ≤ 2*(X.card + Y.card) := by
  classical
  let bad (x : ℤ × ℤ) := a = 0 ∧ 2*b*x.2+d = 0
  let V := S.filter bad
  let U := S.filter (fun x => ¬ bad x)
  have hV : V.card ≤ X.card := by
    apply card_le_card_of_injOn Prod.fst (fun x hx => (hs x (mem_filter.mp hx).1).1)
    intro x hx y hy he
    obtain ⟨ha,hx'⟩ := (mem_filter.mp hx).2
    obtain ⟨_,hy'⟩ := (mem_filter.mp hy).2
    have hb : b ≠ 0 := fun e => h (by rw [ha,e]; ring)
    apply Prod.ext he
    apply mul_left_cancel₀ (mul_ne_zero (show (2:ℤ) ≠ 0 by decide) hb)
    linear_combination hx' - hy'
  have hU : U.card ≤ 2*Y.card := by
    have hm : Set.MapsTo Prod.snd U Y := fun x hx => (hs x (mem_filter.mp hx).1).2.1
    rw [card_eq_sum_card_fiberwise hm,mul_comm 2]
    apply le_trans (sum_le_card_nsmul _ _ 2 ?_) (by simp)
    intro i _
    by_contra! he
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp he
    simp only [U,mem_filter] at hx hy hz
    have h₁ := pair (hs x hx.1.1).2.2 (hs y hy.1.1).2.2 hxy (hx.2.trans hy.2.symm)
    have h₂ := pair (hs x hx.1.1).2.2 (hs z hz.1.1).2.2 hxz (hx.2.trans hz.2.symm)
    have hn : y.1-z.1 ≠ 0 := sub_ne_zero.mpr fun h' => hyz (Prod.ext h' (hy.2.trans hz.2.symm))
    have ha : a = 0 := by
      apply mul_right_cancel₀ hn
      linear_combination h₁ - h₂
    exact hx.1.2 ⟨ha,by simpa [ha] using h₁⟩
  have heq : V.card + U.card = S.card := card_filter_add_card_filter_not bad
  omega

end TwoMarked.Incidence.Conic

#print axioms TwoMarked.Incidence.Conic.crude
