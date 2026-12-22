import LocalLiftCoset
import LocalLiftScale

/-! Integral orbit representatives for all points modulo two, including zero.
The predicate records explicit coordinates modulo doubling and a witnessed
group substitution, not an abstract assertion about orbit classification. -/
noncomputable section
open scoped Classical
namespace TwoMarked.LocalLift
open TwoMarked.Orbit WeierstrassCurve.Affine

variable {K : Type} [Field K] {a b r s : K}

/-- A tensor on an affine orbit specified by a B₀ or a generic C_Q and
an explicit witness of equality in the point group modulo doubles. -/
def Represents (P : (E a b r s).toAffine.Point) (B : Mat K) : Prop :=
  (IsDouble P ∧ B = B0 a b r s) ∨
  (¬IsDouble P ∧ ∃ x y, ∃ h : (E a b r s).toAffine.Nonsingular x y,
    ∃ Q : (E a b r s).toAffine.Point, P+(Q+Q) = Point.some x y h ∧
    y ≠ 0 ∧ (x-r)*(x-s)*(x-(-r-s)) ≠ 0 ∧
    ∃ g : Fin 4 → Orbit.Small K, factor g * (-y) = 1 ∧ transform g (CQ a r s x y) = B)

theorem Represents.label_eq [CharZero K] {P : (E a b r s).toAffine.Point}
    {B : Mat K} (h : Represents P B) : label B = (a,b,r,s) := by
  rcases h with ⟨-,rfl⟩ | ⟨-,x,y,h,-,-,-,-,g,hg,rfl⟩
  · exact label_B0 _ _ _ _
  · exact label_normalized g _ _ _ _ _ _ (equation_curve.mp h.1) hg

section
variable {p : ℕ} [Fact p.Prime] {a b r s m : ℚ_[p]}

/-- Both the uniform dilation and the odd-prime undilated lift. -/
theorem integral_representative (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (hm : m ≠ 0) (hscale : m = 4 ∨ m = 1 ∧ p ≠ 2)
    (P : (E a b r s).toAffine.Point) :
    ∃ B : Mat ℚ_[p], integral B ∧ label B = dilate m (a,b,r,s) ∧
      Represents (scalePoint hm P) B := by
  suffices hex : ∃ B, integral B ∧ Represents (scalePoint hm P) B by
    obtain ⟨B,hB,h⟩ := hex
    exact ⟨B,hB,h.label_eq,h⟩
  by_cases hp : IsDouble P
  · have hm1 : ‖m‖ ≤ 1 := by
      rcases hscale with rfl | ⟨rfl,-⟩
      · exact four_bound
      · simp
    exact ⟨_,zero_lift (mul_le hm1 ha) (mul_le (pow_le hm1 3) hb)
      (mul_le (pow_le hm1 2) hr) (mul_le (pow_le hm1 2) hs),
      Or.inl ⟨(scale_double_iff hm P).mpr hp, rfl⟩⟩
  obtain ⟨x,y,R,Q,h,hy,hrst,h₄,h₁⟩ := finite_lift ha hb hr hs P hp
  have hl : Lifted m a b r s x y := by
    rcases hscale with rfl | ⟨rfl,hodd⟩
    · exact h₄
    · exact h₁ hodd
  obtain ⟨-,-,g,hg,hB,-⟩ := hl
  refine ⟨_,hB,Or.inr ⟨mt (scale_double_iff hm P).mp hp, m^2*x,m^3*y,
    (nonsingular_scaled hm).mpr R,scalePoint hm Q,?_,mul_ne_zero (pow_ne_zero _ hm) hy,
    ?_,g,hg,rfl⟩⟩
  · rw [← scalePoint_add, ← scalePoint_add,h]
    rfl
  · convert mul_ne_zero (pow_ne_zero 6 hm) hrst using 1
    ring

theorem all_at_four (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1)
    (P : (E a b r s).toAffine.Point) :
    ∃ B : Mat ℚ_[p], integral B ∧ label B = dilate 4 (a,b,r,s) ∧
      Represents (scalePoint (m := 4) (by norm_num) P) B :=
  integral_representative ha hb hr hs (by norm_num) (Or.inl rfl) P

theorem all_at_odd (hp : p ≠ 2) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hr : ‖r‖ ≤ 1) (hs : ‖s‖ ≤ 1) (P : (E a b r s).toAffine.Point) :
    ∃ B : Mat ℚ_[p], integral B ∧ label B = (a,b,r,s) ∧ Represents P B := by
  by_cases hP : IsDouble P
  · exact ⟨_,zero_lift ha hb hr hs,label_B0 _ _ _ _,Or.inl ⟨hP,rfl⟩⟩
  obtain ⟨x,y,R,Q,h,hy,hrst,-,h₁⟩ := finite_lift ha hb hr hs P hP
  obtain ⟨-,-,g,hg,hi,hl⟩ := h₁ hp
  simp only [one_pow,one_mul,dilate] at hg hi hl
  exact ⟨_,hi,hl,Or.inr ⟨hP,x,y,R,Q,h,hy,hrst,g,hg,rfl⟩⟩
end

end TwoMarked.LocalLift

#print axioms TwoMarked.LocalLift.all_at_four
#print axioms TwoMarked.LocalLift.all_at_odd
