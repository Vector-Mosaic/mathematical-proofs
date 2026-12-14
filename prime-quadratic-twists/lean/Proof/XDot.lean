import XCycles
import XPaint

/-!
# Alternating sums on the marked four-cycles at 103

Compute the alternating sum before multiplying by five. Up to sign it is
(100,1) on every wheel. Its fivefold multiple is (35,4), whose triple
is the nonzero point (75,0) of order two. All coordinate checks use
polynomial identities over the prime field, with denominators cleared.
-/

noncomputable section
namespace PrimeTwists.Marked11
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve

private abbrev Group103 := (base R).toAffine.Point

private def Coord (P : Group103) (x y : R) : Prop :=
  ∃ h : (base R).toAffine.Nonsingular x y, P = Point.some x y h

private theorem colored (a b x y : R)
    (h : x11 a b = x ∧ b ≠ 1 ∧ 108 * (2*b^2*a-1+3*b-4*b^2) = y*(1-b) ∧
      y^2 = x^3 - 432*x + 8208) : Coord (paint a b) x y := by
  have hv : y11 a b = y := by
    rw [y11, ← mul_div_assoc]
    exact (div_eq_iff (sub_ne_zero.mpr h.2.1.symm)).mpr h.2.2.1
  have : (base R).IsElliptic := base_elliptic (by decide) (by decide) (by decide)
  have hs : (base R).toAffine.Nonsingular x y := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff']
    simp only [base]
    linear_combination h.2.2.2
  refine ⟨hs, ?_⟩
  rw [paint, h.1, hv, dite_eq_left hs]

private theorem Coord.neg {P : Group103} {x y : R} (h : Coord P x y) :
    Coord (-P) x (-y) := by
  obtain ⟨h,rfl⟩ := h
  rw [Point.neg_some, show -y = (base R).toAffine.negY x y by simp [negY, base]]
  exact ⟨_, rfl⟩

private theorem sum_coord {x y u v m a b : R} (hP : (base R).toAffine.Nonsingular x y)
    (hQ : (base R).toAffine.Nonsingular u v)
    (h : ¬ (x = u ∧ y = (base R).toAffine.negY u v))
    (hs : (base R).toAffine.slope x u y v = m) (hx : m^2-x-u = a) (hy : m*(x-a)-y = b) :
    Coord (Point.some x y hP + Point.some u v hQ) a b := by
  have ha : (base R).toAffine.addX x u m = a := by
    simp only [addX, base]
    linear_combination hx
  have hb : (base R).toAffine.addY x u y m = b := by
    rw [addY, negAddY, ha]
    simp only [negY, base]
    linear_combination hy
  rw [Point.add_some h, ← ha, ← hb, ← hs]
  exact ⟨_,rfl⟩

private theorem Coord.chord {P Q : Group103} {x y u v : R}
    (hP : Coord P x y) (hQ : Coord Q u v) (m a b : R)
    (h : x ≠ u ∧ y-v = m*(x-u) ∧ m^2-x-u = a ∧ m*(x-a)-y = b) :
    Coord (P+Q) a b := by
  obtain ⟨hP,rfl⟩ := hP
  obtain ⟨hQ,rfl⟩ := hQ
  have hs : (base R).toAffine.slope x u y v = m := by
    rw [slope_of_X_ne h.1]
    exact (div_eq_iff (sub_ne_zero.mpr h.1)).mpr h.2.1
  exact sum_coord hP hQ (fun he => h.1 he.1) hs h.2.2.1 h.2.2.2

private theorem Coord.double {P : Group103} {x y : R} (hP : Coord P x y) (m a b : R)
    (h : y ≠ -y ∧ 3*x^2-432 = m*(y- -y) ∧ m^2-x-x = a ∧ m*(x-a)-y = b) :
    Coord (P+P) a b := by
  obtain ⟨hP,rfl⟩ := hP
  have hy : y ≠ (base R).toAffine.negY x y := by simpa [negY, base] using h.1
  have hs : (base R).toAffine.slope x x y y = m := by
    rw [slope_of_Y_ne rfl hy]
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    simp only [base,negY]
    linear_combination h.2.1
  exact sum_coord hP hP (fun he => hy he.2) hs h.2.2.1 h.2.2.2

private def SixTest (P : Group103) : Prop :=
  (6 : ℕ) • P = 0 ∧ (3 : ℕ) • P ≠ 0

private theorem SixTest.neg {P : Group103} (h : SixTest (-P)) : SixTest P := by
  rw [← zero_sub P] at h
  simp only [SixTest, nsmul_sub, nsmul_zero] at h
  simpa only [SixTest, zero_sub, ne_eq, neg_eq_zero] using h

private theorem coord_order {P : Group103} (hP : Coord P 100 1) :
    SixTest ((5 : ℕ) • P) := by
  have h₂ := hP.double 55 44 92 (by decide)
  have h₃ := hP.chord h₂ 37 92 89 (by decide)
  have h₅ : Coord ((5 : ℕ) • P) 35 4 := by
    rw [show (5 : ℕ) = 2 + (1 + 2) by decide, add_smul, add_smul, one_smul, two_nsmul]
    exact h₂.chord h₃ 45 35 4 (by decide)
  have h₁₀ := h₅.double 32 27 46 (by decide)
  have h₁₅ : Coord ((3 : ℕ) • ((5 : ℕ) • P)) 75 0 := by
    rw [show (3 : ℕ) = 1 + 2 by decide, add_smul, one_smul, two_nsmul]
    exact h₅.chord h₁₀ 72 75 0 (by decide)
  obtain ⟨h,he⟩ := h₁₅
  unfold SixTest
  rw [show (6 : ℕ) = 2 * 3 by decide, mul_smul, he, two_nsmul]
  refine ⟨neg_eq_iff_add_eq_zero.mp ?_, Point.some_ne_zero h⟩
  rw [Point.neg_some, Point.some.injEq]
  simp [base, negY]

private theorem coord_order' {P : Group103} (hP : Coord P 100 102) :
    SixTest ((5 : ℕ) • P) := by
  apply SixTest.neg
  rw [← zero_sub ((5 : ℕ) • P), ← nsmul_zero (5 : ℕ), ← nsmul_sub, zero_sub]
  exact coord_order (by simpa only [show -(102 : R) = 1 by decide] using hP.neg)

private theorem wheel_order {A B C D : Vertex} (h : Wheel A B C D) :
    SixTest (dot A - dot B + dot C - dot D) := by
  unfold dot
  rw [add_sub_assoc, ← nsmul_sub, ← nsmul_sub, ← nsmul_add, sub_eq_add_neg, sub_eq_add_neg]
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · have f := (colored 11 20 25 63 (by decide)).chord
      (colored 71 25 51 58 (by decide)).neg 31 61 57 (by decide)
    have g := (colored 92 13 71 64 (by decide)).chord
      (colored 65 57 32 28 (by decide)).neg 5 25 63 (by decide)
    exact coord_order (f.chord g 17 100 1 (by decide))
  · have f := (colored 13 60 27 57 (by decide)).chord
      (colored 46 71 43 52 (by decide)).neg 64 9 65 (by decide)
    have g := (colored 62 63 22 44 (by decide)).chord
      (colored 33 102 60 42 (by decide)).neg 14 11 7 (by decide)
    exact coord_order' (f.chord g 74 100 102 (by decide))
  · have f := (colored 18 47 83 89 (by decide)).chord
      (colored 98 56 68 34 (by decide)).neg 70 11 7 (by decide)
    have g := (colored 84 91 44 92 (by decide)).chord
      (colored 41 3 19 79 (by decide)).neg 81 9 65 (by decide)
    exact coord_order' (f.chord g 74 100 102 (by decide))
  · have f := (colored 21 68 48 76 (by decide)).chord
      (colored 77 95 3 55 (by decide)).neg 67 9 65 (by decide)
    have g := (colored 63 33 72 96 (by decide)).chord
      (colored 100 23 20 7 (by decide)).neg 0 11 7 (by decide)
    exact coord_order' (f.chord g 74 100 102 (by decide))
  · have f := (colored 22 87 85 77 (by decide)).chord
      (colored 83 84 90 83 (by decide)).neg 71 25 63 (by decide)
    have g := (colored 48 8 45 45 (by decide)).chord
      (colored 42 99 65 31 (by decide)).neg 58 61 57 (by decide)
    exact coord_order (f.chord g 17 100 1 (by decide))

/-- Rotating the marked cycle can only negate the alternating sum. -/
theorem listed_order {A B C D : Vertex} (h : Listed A B C D) :
    let Y := dot A - dot B + dot C - dot D
    (6 : ℕ) • Y = 0 ∧ (3 : ℕ) • Y ≠ 0 := by
  change SixTest _
  rcases h with h | h | h | h
  · exact wheel_order h
  · apply SixTest.neg
    rw [show -(dot A - dot B + dot C - dot D) = dot B - dot C + dot D - dot A by abel]
    exact wheel_order h
  · rw [show dot A - dot B + dot C - dot D = dot C - dot D + dot A - dot B by abel]
    exact wheel_order h
  · apply SixTest.neg
    rw [show -(dot A - dot B + dot C - dot D) = dot D - dot A + dot B - dot C by abel]
    exact wheel_order h

#print axioms listed_order
end PrimeTwists.Marked11
