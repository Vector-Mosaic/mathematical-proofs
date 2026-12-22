import QuarticTensor
import QuarticGapAlgebra
import OrbitGeometric

/-!
# Quartics on the distinguished section

The zeroth slot is the homogenization of four times the completed cubic,
including the extra root at infinity. The remaining slots retain the
marked point on their respective line pencil.
-/

noncomputable section
namespace TwoMarked.QuarticGap
open Orbit Matrix

variable {K : Type}
section
variable [CommRing K]

def cubicForm (a b r s : K) : Q K :=
  ⟨b^2 + 4*r*s*(r+s), 2*a*b - 4*(r^2+r*s+s^2), a^2, 4, 0⟩

def pencilForm (a b r s : K) : Q K :=
  ⟨1, 2*a, a^2 - 6*r, 4*b - 2*a*r, (r+2*s)^2⟩

theorem eval_cubicForm (a b r s x : K) :
    eval (cubicForm a b r s) 1 x = (a*x+b)^2 + 4*(x-r)*(x-s)*(x-(-r-s)) := by
  simp [eval,cubicForm]
  ring

theorem eval_pencilForm (a b r s m : K) :
    eval (pencilForm a b r s) m 1 = (m^2+a*m-r)^2 -
      4*(s*(-r-s)+m^2*r-b*m) := by
  simp [eval,pencilForm]
  ring

theorem eval_pencilForm_charpoly (a b r s m : K) :
    eval (pencilForm a b r s) m 1 = (quartic a b r s).eval (-m) := by
  simp [eval,pencilForm,quartic]
  ring

set_option maxHeartbeats 1500000 in
theorem quarticOf_B0 (a b r s : K) (i : Fin 4) :
    quarticOf (B0 a b r s) i =
    ![cubicForm a b r s, pencilForm a b r s, pencilForm a b s r, pencilForm a b (-r-s) r] i := by
  fin_cases i <;> ext <;>
    simp [quarticOf, firstQuartic, discrQuad, qmid, leftQuad, quad, slice, unrow,
      vecMul, dotProduct, Fin.sum_univ_four, row, coord, orient, swapPair, B0,
      Matrix.det_fin_two,cubicForm,pencilForm] <;> ring

end

variable [Field K]

theorem disc_cubicForm (a b r s : K) :
    disc (cubicForm a b r s) = 256 * (weier a b r s).Δ := by
  simp [disc, cubicForm, weier, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem disc_pencilForm (a b r s : K) :
    disc (pencilForm a b r s) = 256 * (weier a b r s).Δ := by
  simp [disc, pencilForm, weier, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem disc_B0 (a b r s : K) (i : Fin 4) :
    disc (quarticOf (B0 a b r s) i) = 256 * (weier a b r s).Δ := by
  rw [quarticOf_B0]
  have he : weier a b s r = weier a b r s := by
    ext <;> simp [weier] <;> ring
  have he' : weier a b (-r-s) r = weier a b r s := by
    ext <;> simp [weier] <;> ring
  fin_cases i <;> simp [disc_cubicForm, disc_pencilForm, he, he']

end TwoMarked.QuarticGap

