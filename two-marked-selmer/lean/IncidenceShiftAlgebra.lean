import IncidenceCurves
import TransferencePencilRoot

/-! # Rank-one perturbations of the determinant pairing -/
namespace TwoMarked.Incidence.Chart
open TwoMarked.Flags TwoMarked.Incidence.Pencil
open scoped Classical
noncomputable section
namespace Shift

variable {K : Type} [Field K]

abbrev Row (K : Type) := Fin 2 → K

def Q (e f a b c d : K) (x y : Row K) : K :=
  -(2*a*b) * x 0 * y 0 + (e*f-a*d-b*c) * (x 0 * y 1 + x 1 * y 0) -
    2*c*d * x 1 * y 1

def tensor (s t : Row K) : Row K := ![s 0 * t 1, s 1 * t 0]
def vol (s t : Row K) : K := s 0 * t 1 - s 1 * t 0

theorem symm (e f a b c d : K) (x y : Row K) :
    Q e f a b c d x y = Q e f a b c d y x := by
  unfold Q
  ring

theorem rank_one {e f a b c d : K} (h : 4*a*b*c*d = (e*f-a*d-b*c)^2)
    (x y z : Row K) :
    Q e f a b c d x x * Q e f a b c d y z =
      Q e f a b c d x y * Q e f a b c d x z := by
  unfold Q
  linear_combination (x 0*y 1 - x 1*y 0) * (x 0*z 1 - x 1*z 0) * h

def polar (e f a b c d : K) (s t S T : Row K) : K :=
  (f*s 1*t 1)*(e*S 0*T 0) + (e*s 0*t 0)*(f*S 1*T 1) -
    (a*s 0*t 1+c*s 1*t 0)*(b*S 0*T 1+d*S 1*T 0) -
    (b*s 0*t 1+d*s 1*t 0)*(a*S 0*T 1+c*S 1*T 0)

theorem split_polar (e f a b c d : K) (s t S T : Row K) :
    polar e f a b c d s t S T =
    e*f * vol s S * vol t T + Q e f a b c d (tensor s t) (tensor S T) := by
  simp [polar,vol,Q,tensor]
  ring

theorem defect_algebra {a b c uvw P Q R T U V : K}
    (ha : a ≠ 0) {l : K} (hl : l ≠ 0)
    (hP : a*P = b^2) (hQ : a*Q = c^2)
    (hs : a*(uvw+l) = b*c)
    (hR : a*R = b*(U-l)) (hT : a*T = c*(U-l))
    (hV : a*V = (U-l)^2) :
    let s := b*c - a*uvw
    let d := a*U-s
    a ≠ 0 ∧ s ≠ 0 ∧ a*P = b^2 ∧ a*Q = c^2 ∧ a^2*R = b*d ∧ a^2*T = c*d ∧ a^3*V = d^2 := by
  have h₁ : b*c-a*uvw = a*l := by linear_combination -hs
  dsimp
  rw [h₁]
  refine ⟨ha,mul_ne_zero ha hl,hP,hQ,?_,?_,?_⟩
  · linear_combination a*hR
  · linear_combination a*hT
  · linear_combination a^2*hV

def relation (a b c uvw P Q R T U V : K) : Prop :=
  let s := b*c - a*uvw
  let d := a*U-s
  a ≠ 0 ∧ s ≠ 0 ∧ a*P = b^2 ∧ a*Q = c^2 ∧ a^2*R = b*d ∧ a^2*T = c*d ∧ a^3*V = d^2

theorem weighted {D a b c uvw P Q R T U V : K} (hD : D ≠ 0)
    {e f g h i j : K} (hef : e*f ≠ 0) (hx : 4*g*h*i*j = (e*f-g*j-h*i)^2)
    {x y X Y : Row K} (hx' : vol x X ≠ 0) (hy' : vol y Y ≠ 0)
    (han : a ≠ 0)
    (ha : D*a = polar e f g h i j x y x y)
    (hb : D*b = polar e f g h i j x y x Y)
    (hc : D*c = polar e f g h i j x y X y)
    (hm : D*uvw = polar e f g h i j x Y X y)
    (hP : D*P = polar e f g h i j x Y x Y)
    (hQ : D*Q = polar e f g h i j X y X y)
    (hR : D*R = polar e f g h i j x Y X Y)
    (hT : D*T = polar e f g h i j X y X Y)
    (hU : D*U = polar e f g h i j x y X Y)
    (hV : D*V = polar e f g h i j X Y X Y) :
    relation a b c uvw P Q R T U V := by
  have h₀ (s : Row K) : vol s s = 0 := by unfold vol; ring
  have h₁ : vol Y y = - vol y Y := by unfold vol; ring
  simp only [split_polar,h₀,h₁,zero_mul,mul_zero,zero_add,mul_neg] at ha hb hc hm hP hQ hR hT hU hV
  let l := e*f * vol x X * vol y Y / D
  have hl : l ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hef hx') hy') hD
  have hl' : D*l = e*f * vol x X * vol y Y := mul_div_cancel₀ _ hD
  have hM : D*(uvw+l) = Shift.Q e f g h i j (tensor x Y) (tensor X y) := by
    rw [mul_add,hm,hl']; ring
  have hN : D*(U-l) = Shift.Q e f g h i j (tensor x y) (tensor X Y) := by
    rw [mul_sub,hU,hl']; ring
  have eq (u v : Row K) (F G H : K)
      (hf : D*F = Shift.Q e f g h i j u v)
      (hg : D*G = Shift.Q e f g h i j (tensor x y) u)
      (hh : D*H = Shift.Q e f g h i j (tensor x y) v) : a*F = G*H := by
    apply mul_left_cancel₀ (mul_ne_zero hD hD)
    rw [mul_mul_mul_comm,ha,hf,mul_mul_mul_comm,hg,hh,rank_one hx]
  apply defect_algebra han hl
  · rw [sq]; exact eq _ _ _ _ _ hP hb hb
  · rw [sq]; exact eq _ _ _ _ _ hQ hc hc
  · exact eq _ _ _ _ _ hM hb hc
  · exact eq _ _ _ _ _ hR hb hN
  · exact eq _ _ _ _ _ hT hc hN
  · rw [sq]; exact eq _ _ _ _ _ hV hN hN

end Shift
end
end TwoMarked.Incidence.Chart
