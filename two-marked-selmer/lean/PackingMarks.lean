import Division
import ClassBoundPoints

/-! # Recovering an integral label from two points on a short cubic

The divided difference of the cubic along the chord gives a polynomial
identity even at coincident points, where it represents the tangent. Thus no
exceptional multiplicity is required in counting the entire fibre. -/

noncomputable section
namespace TwoMarked.Packing
open Division Finset

def markedPoint (x : Label) (t : ℤ) : ℤ × ℤ :=
  (36*t + 3*x.1^2, 108*(x.1*t + x.2.1))

def first (x : Label) := markedPoint x x.2.2.1
def second (x : Label) := markedPoint x x.2.2.2

theorem first_eq (x : Label) :
    (first x).2^2 = (first x).1^3 + (coeff x).1*(first x).1 + (coeff x).2 := by
  simp only [first, markedPoint, coeff, model, third, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

theorem second_eq (x : Label) :
    (second x).2^2 = (second x).1^3 + (coeff x).1*(second x).1 + (coeff x).2 := by
  simp only [second, markedPoint, coeff, model, third, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  ring

theorem slope (x : Label) :
    3 * x.1 * ((first x).1 - (second x).1) = (first x).2 - (second x).2 := by
  simp only [first, second, markedPoint]
  ring

theorem secant (x : Label) :
    3 * x.1 * ((first x).2 + (second x).2) =
      (first x).1^2 + (first x).1*(second x).1 + (second x).1^2 + (coeff x).1 := by
  simp only [first, second, markedPoint, coeff, model, third, WeierstrassCurve.c₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

private theorem tangent_nonzero {x : Label} (hx : (model x).Δ ≠ 0)
    (hxz : (first x).1 = (second x).1) : (first x).2 + (second x).2 ≠ 0 := by
  intro hz
  have h := slope x
  rw [← hxz, sub_self, mul_zero] at h
  have hu : (first x).2 = 0 := by omega
  have hs := secant x
  rw [hz, mul_zero, ← hxz] at hs
  have ha : (coeff x).1 = -3 * (first x).1^2 := by linarith
  have he := first_eq x
  rw [hu, ha] at he
  have hb : (coeff x).2 = 2 * (first x).1^3 := by linarith
  apply (mul_ne_zero (by decide : (136048896 : ℤ) ≠ 0) hx)
  rw [← discr_eq]
  simp only [poly, Cubic.discr, ha, hb]
  ring

theorem recover {x y : Label} (hx : (model x).Δ ≠ 0)
    (hc : coeff x = coeff y) (hp : first x = first y) (hq : second x = second y) :
    x = y := by
  have ha : x.1 = y.1 := by
    by_cases h : (first x).1 = (second x).1
    · have hy := secant y
      rw [← hp, ← hq, ← hc, ← secant x] at hy
      have := mul_right_cancel₀ (tangent_nonzero hx h) hy
      omega
    · have hy := slope y
      rw [← hp, ← hq, ← slope x] at hy
      have := mul_right_cancel₀ (sub_ne_zero.mpr h) hy
      omega
  simp only [first, second, markedPoint, Prod.mk.injEq, ← ha] at hp hq
  have hr : x.2.2.1 = y.2.2.1 := by omega
  rw [← hr] at hp
  exact Prod.ext ha (Prod.ext (by omega) (Prod.ext hr (by omega)))

theorem point_size {x : Label} {H : ℕ} (hx : x ∈ family H)
    (t : ℤ) (ht : t.natAbs ≤ H^2) :
    (markedPoint x t).1.natAbs ≤ (10*H)^2 ∧ (markedPoint x t).2.natAbs ≤ (10*H)^3 := by
  obtain ⟨ha,hb,_⟩ := mem_family.mp hx
  dsimp [markedPoint]
  constructor
  · refine (Int.natAbs_add_le ..).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_pow, show (36:ℤ).natAbs = 36 from rfl,
      show (3:ℤ).natAbs = 3 from rfl]
    calc
      _ ≤ 36 * H^2 + 3 * H^2 := by gcongr
      _ = 39 * H^2 := by ring
      _ ≤ 100 * H^2 := by gcongr; omega
      _ = _ := by ring
  · rw [Int.natAbs_mul, show (108:ℤ).natAbs = 108 from rfl]
    refine Nat.mul_le_mul_left _ (Int.natAbs_add_le ..) |>.trans ?_
    rw [Int.natAbs_mul]
    calc
      _ ≤ 108*(H*H^2+H^3) := by gcongr
      _ = 216*H^3 := by ring
      _ ≤ 1000*H^3 := by gcongr; omega
      _ = _ := by ring

theorem coeff_size {x : Label} {H : ℕ} (hx : x ∈ family H) :
    (coeff x).1.natAbs ≤ (20*H)^4 ∧ (coeff x).2.natAbs ≤ (20*H)^6 := by
  obtain ⟨ha,_,hr,hs,_⟩ := mem_family.mp hx
  obtain ⟨h₁,h₂⟩ : (first x).1.natAbs ≤ (10*H)^2 ∧ (first x).2.natAbs ≤ (10*H)^3 :=
    point_size hx _ hr
  obtain ⟨h₃,h₄⟩ : (second x).1.natAbs ≤ (10*H)^2 ∧ (second x).2.natAbs ≤ (10*H)^3 :=
    point_size hx _ hs
  have ha' : (coeff x).1.natAbs ≤ (20*H)^4 := by
    rw [show (coeff x).1 = 3*x.1*((first x).2+(second x).2) -
      ((first x).1^2+(first x).1*(second x).1+(second x).1^2) by linarith [secant x]]
    refine (Int.natAbs_sub_le ..).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, show (3:ℤ).natAbs = 3 from rfl]
    apply (Nat.add_le_add (Nat.mul_le_mul_left _ (Int.natAbs_add_le ..))
      (Int.natAbs_add_le ..)).trans
    apply (Nat.add_le_add_left (Nat.add_le_add_right (Int.natAbs_add_le ..) _) _).trans
    simp only [Int.natAbs_mul, Int.natAbs_pow]
    calc
      _ ≤ 3*H*((10*H)^3+(10*H)^3)+(((10*H)^2)^2+(10*H)^2*(10*H)^2+((10*H)^2)^2) :=
        by gcongr
      _ = 36000 * H^4 := by ring
      _ ≤ 160000 * H^4 := by gcongr; omega
      _ = _ := by ring
  refine ⟨ha', ?_⟩
  rw [show (coeff x).2 = (first x).2^2 - ((first x).1^3 + (coeff x).1*(first x).1)
    by linarith [first_eq x]]
  apply (Int.natAbs_sub_le ..).trans
  apply (Nat.add_le_add_left (Int.natAbs_add_le ..) _).trans
  simp only [Int.natAbs_pow, Int.natAbs_mul]
  calc
    _ ≤ ((10*H)^3)^2 + (((10*H)^2)^3+(20*H)^4*(10*H)^2) := by gcongr
    _ = 18000000 * H^6 := by ring
    _ ≤ 64000000 * H^6 := by gcongr; omega
    _ = _ := by ring

end TwoMarked.Packing
