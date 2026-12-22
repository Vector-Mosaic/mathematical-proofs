import Orbit
import LocalLiftDouble
import TwoMarked

/-! The finite-place dilation and the exact invariant label of the integral lift. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open WeierstrassCurve WeierstrassCurve.Affine TwoMarked.Orbit

def E {K : Type} [CommRing K] (a b r s : K) : WeierstrassCurve K :=
  ⟨a,0,b, r*s+r*(-r-s)+s*(-r-s), -(r*s*(-r-s))⟩

theorem model_eq (L : Label) {K : Type} [Field K] :
    (model L).toAffine.baseChange K = (E (L.1 : K) L.2.1 L.2.2.1 L.2.2.2).toAffine := by
  simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, E, model, third]

theorem equation_curve {K : Type} [Field K] {a b r s x y : K} :
    (E a b r s).toAffine.Equation x y ↔ curve a b r s x y := by
  rw [equation_iff]
  simp only [E, curve]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

variable {p : ℕ} [Fact p.Prime]
variable {a b r s x y m : ℚ_[p]}

lemma integral_b (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) :
    ‖(E a b r s).b₂‖ ≤ 1 ∧ ‖(E a b r s).b₄‖ ≤ 1 ∧ ‖(E a b r s).b₆‖ ≤ 1 := by
  have ht : ‖-r-s‖ ≤ 1 := sub_le (by rwa [norm_neg]) hs
  simp only [E, b₂, b₄, b₆, mul_zero, add_zero]
  exact ⟨pow_le ha 2, add_le (mul_le two_bound
    (add_le (add_le (mul_le hr hs) (mul_le hr ht)) (mul_le hs ht))) (mul_le ha hb),
    add_le (pow_le hb 2) (mul_le four_bound (by rw [norm_neg]; exact mul_le (mul_le hr hs) ht))⟩

lemma integral_y (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) (hc : curve a b r s x y) : ‖y‖ ≤ 1 := by
  by_contra! h
  have hl : ‖a*x+b‖ ≤ 1 := add_le (mul_le ha hx) hb
  have hh : ‖y+(a*x+b)‖ = ‖y‖ := by
    rw [Padic.add_eq_max_of_ne (hl.trans_lt h).ne', max_eq_left (hl.trans h.le)]
  have ht : ‖-r-s‖ ≤ 1 := sub_le (by rwa [norm_neg]) hs
  have hle := mul_le (mul_le (sub_le hx hr) (sub_le hx hs)) (sub_le hx ht)
  rw [← show _ = _ from hc, show y^2+(a*x+b)*y=y*(y+(a*x+b)) by ring, norm_mul, hh] at hle
  exact (one_lt_mul_of_lt_of_le h h.le).not_ge hle

theorem scale_bound (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (P : (E a b r s).toAffine.Nonsingular x y) (hP : ¬IsDouble (Point.some x y P)) :
    ‖16*x‖ ≤ 1 := by
  obtain ⟨hc,hd,he⟩ := integral_b ha hb hr hs
  exact le_of_not_gt (fun hx => hP (near_infinity hc hd he P hx))

def Lifted (m a b r s x y : ℚ_[p]) : Prop :=
  ‖m^2*x‖ ≤ 1 ∧ ‖m^3*y‖ ≤ 1 ∧
  ∃ g : Fin 4 → Orbit.Small ℚ_[p],
    factor g * (-(m^3*y)) = 1 ∧
    let B := transform g (CQ (m*a) (m^2*r) (m^2*s) (m^2*x) (m^3*y))
    integral B ∧ label B = dilate m (a,b,r,s)

theorem scaled_lift (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (hm : ‖m‖ ≤ 1) (hm0 : m ≠ 0) (hsx : ‖m^2*x‖ ≤ 1) (hy0 : y ≠ 0)
    (hc : curve a b r s x y) : Lifted m a b r s x y := by
  have ha' := mul_le hm ha
  have hb' := mul_le (pow_le hm 3) hb
  have hr' := mul_le (pow_le hm 2) hr
  have hs' := mul_le (pow_le hm 2) hs
  have hsc := curve_scale hc m
  have hsy := integral_y ha' hb' hr' hs' hsx hsc
  have hsn := mul_ne_zero (pow_ne_zero 3 hm0) hy0
  obtain ⟨g,hg,-,hi⟩ := integral_lift ha' hb' hr' hs' hsx hsy hsn hsc
  have hg' : factor g * (-(m^3*y)) = 1 := by rw [hg]; field_simp
  exact ⟨hsx,hsy,g,hg',hi,label_normalized g _ _ _ _ _ _ hsc hg'⟩

theorem at_four (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (P : (E a b r s).toAffine.Nonsingular x y) (hP : ¬IsDouble (Point.some x y P))
    (hy0 : y ≠ 0) : Lifted 4 a b r s x y := by
  refine scaled_lift ha hb hr hs four_bound (by norm_num) ?_ hy0 (equation_curve.mp P.1)
  rw [show (4 : ℚ_[p])^2 = 16 by norm_num]
  exact scale_bound ha hb hr hs P hP

theorem at_odd (hp : p ≠ 2) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (P : (E a b r s).toAffine.Nonsingular x y) (hP : ¬IsDouble (Point.some x y P))
    (hy0 : y ≠ 0) : Lifted 1 a b r s x y := by
  have hp2 : Nat.Coprime p 2 :=
    (Nat.coprime_primes (Fact.out : Nat.Prime p) Nat.prime_two).mpr hp
  have h16 : ‖(16 : ℚ_[p])‖ = 1 := by
    have h := Padic.norm_natCast_eq_one_iff (p := p) (n := 2^4) |>.mpr (hp2.pow_right _)
    norm_num at h
    exact h
  have h := scale_bound ha hb hr hs P hP
  rw [norm_mul,h16,one_mul] at h
  exact scaled_lift ha hb hr hs (by simp) one_ne_zero (by simpa) hy0 (equation_curve.mp P.1)
end TwoMarked.LocalLift
