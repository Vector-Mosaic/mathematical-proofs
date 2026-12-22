import QuarticGapBasic

/-! # The two leading coefficient identities after a pivot -/

noncomputable section
namespace TwoMarked.QuarticGap

section
variable {K : Type} [CommRing K]

def flip (f : Q K) : Q K := ⟨f.e, f.d, f.c, f.b, f.a⟩

theorem flip_eval (f : Q K) (x y : K) : eval (flip f) x y = eval f y x := by
  simp only [eval, flip]
  ring

theorem flip_disc (f : Q K) : disc (flip f) = disc f := by
  simp only [disc, flip]
  ring

/-- The input shear (X,Y) ↦ (X,Y+uX). -/
def shear (f : Q K) (u : K) : Q K :=
  ⟨f.a+f.b*u+f.c*u^2+f.d*u^3+f.e*u^4,
   f.b+2*f.c*u+3*f.d*u^2+4*f.e*u^3,
   f.c+3*f.d*u+6*f.e*u^2, f.d+4*f.e*u, f.e⟩

theorem shear_eval (f : Q K) (u x y : K) :
    eval (shear f u) x y = eval f x (y+u*x) := by
  simp only [eval, shear]
  ring

def I (f : Q K) := 12*f.a*f.e - 3*f.b*f.d + f.c^2

def J (f : Q K) :=
  72*f.a*f.c*f.e + 9*f.b*f.c*f.d - 27*f.a*f.d^2 - 27*f.b^2*f.e - 2*f.c^3

theorem disc_formula (f : Q K) : 27*disc f = 4*I f^3 - J f^2 := by
  unfold disc I J
  ring

theorem shear_I (f : Q K) (u : K) : I (shear f u) = I f := by
  simp only [shear, I]
  ring

set_option maxHeartbeats 800000 in
theorem shear_J (f : Q K) (u : K) : J (shear f u) = J f := by
  simp only [shear, J]
  ring

theorem eval_scale (f : Q K) (u x y : K) :
    eval f (u*x) (u*y) = u^4 * eval f x y := by
  unfold eval
  ring

def colSwap (m : Orbit.Small K) : Orbit.Small K :=
  !![m 0 1,m 0 0; m 1 1,m 1 0]

def rowSwap (m : Orbit.Small K) : Orbit.Small K :=
  !![m 1 0,m 1 1; m 0 0,m 0 1]

theorem colSwap_det (m : Orbit.Small K) : (colSwap m).det = -m.det := by
  simp [colSwap, Matrix.det_fin_two]

theorem rowSwap_det (m : Orbit.Small K) : (rowSwap m).det = -m.det := by
  simp [rowSwap, Matrix.det_fin_two]
  ring

theorem Transforms.col {m : Orbit.Small K} {f g : Q K} (h : Transforms m f g) :
    Transforms (colSwap m) (flip f) g := by
  intro x y
  rw [flip_eval, colSwap_det, neg_sq]
  simpa [colSwap] using h x y

theorem Transforms.row {m : Orbit.Small K} {f g : Q K} (h : Transforms m f g) :
    Transforms (rowSwap m) f (flip g) := by
  intro x y
  rw [flip_eval, rowSwap_det, neg_sq]
  simpa [rowSwap, add_comm] using h y x
end

section
variable {K : Type} [Field K] [CharZero K]

theorem shear_disc (f : Q K) (u : K) : disc (shear f u) = disc f := by
  apply mul_left_cancel₀ (by norm_num : (27:K) ≠ 0)
  rw [disc_formula, disc_formula, shear_I, shear_J]

omit [CharZero K] in
/-- After row elimination at a maximal pivot, the remaining diagonal is (1,t).
Both elementary basis changes are explicit. -/
theorem pivot_change {m : Orbit.Small K} {f g : Q K} (h : Transforms m f g)
    (h₀ : m 0 0 ≠ 0) (x y : K) :
    let u := m 0 1 / m 0 0
    let v := m 1 0 / m 0 0
    let t := m.det / (m 0 0)^2
    eval (shear f u) x (t*y) = t^2 * eval g (x-v*y) y := by
  dsimp only
  rw [shear_eval]
  apply mul_left_cancel₀ (pow_ne_zero 4 h₀)
  rw [← eval_scale]
  have H := h (x - m 1 0 / m 0 0 * y) y
  rw [show m 0 0*(x-m 1 0/m 0 0*y)+m 1 0*y = m 0 0*x by field_simp; ring,
      show m 0 1*(x-m 1 0/m 0 0*y)+m 1 1*y =
          m 0 0*(m.det/(m 0 0)^2*y+m 0 1/m 0 0*x) by
            rw [Matrix.det_fin_two]; field_simp; ring] at H
  rw [H]
  field_simp

omit [CharZero K] in
theorem leading {F g : Q K} {t v : K}
    (h : ∀ x y, eval F x (t*y) = t^2 * eval g (x-v*y) y) :
    F.a = t^2*g.a := by
  simpa [eval] using h 1 0

theorem second {F g : Q K} {t v : K} (ht : t ≠ 0)
    (h : ∀ x y, eval F x (t*y) = t^2 * eval g (x-v*y) y) :
    F.b = t*(g.b-4*v*g.a) := by
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (12:K) ≠ 0) ht)
  unfold eval at h
  linear_combination h 2 1 - h (-2) 1 - 2 * h 1 1 + 2 * h (-1) 1

end
end TwoMarked.QuarticGap
