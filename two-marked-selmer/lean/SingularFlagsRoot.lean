import SingularFlagsMinor
import SingularFlagsUniversal

/-! A smooth point of the composed discriminant supplies a rational double root
for each binary quartic. No extraction of roots or passage to an extension is needed. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap

variable {K : Type} [Field K]

def dx (f : Q K) (x y : K) : K :=
  4*f.a*x^3 + 3*f.b*x^2*y + 2*f.c*x*y^2 + f.d*y^3

def dy (f : Q K) (x y : K) : K :=
  f.b*x^3 + 2*f.c*x^2*y + 3*f.d*x*y^2 + 4*f.e*y^3

def Stationary (f : Q K) (x y : K) : Prop :=
  dx f x y = 0 ∧ dy f x y = 0

theorem stationary_of_grad {f : Q K} (hd : disc f = 0)
    (hn : grad f ≠ ⟨0,0,0,0,0⟩) :
    ∃ m : Orbit.Small K, m.det = 1 ∧ Stationary f (m 0 0) (m 0 1) := by
  have h₁ := minor_1 f
  have h₂ := minor_2 f
  have h₃ := minor_3 f
  have h₄ := minor_4 f
  have he := euler_x f
  have hf := euler_y f
  have hp := polar_x f
  have hq := polar_y f
  rw [hd, zero_mul, sub_eq_zero] at h₁ h₂ h₃ h₄
  rw [hd, mul_zero] at he hf
  by_cases ha : (grad f).a = 0
  · have hb : (grad f).b = 0 := by simpa [ha] using h₁
    have hc : (grad f).c = 0 := by simpa [hb] using h₄
    have hD : (grad f).d = 0 := by simpa [hc] using h₃

    have hE : (grad f).e ≠ 0 := by
      intro hz
      apply hn
      exact Q.ext ha hb hc hD hz
    have hdy : 4*f.e = 0 := by
      apply (mul_eq_zero.mp _).resolve_right hE
      simpa [hb,hc,hD] using hf
    have hdx : f.d = 0 := by
      apply (mul_eq_zero.mp _).resolve_right hE
      simpa [hb,hc,hD] using hp
    refine ⟨!![0,1;-1,0], by simp [Matrix.det_fin_two], ?_⟩
    simpa [Stationary,dx,dy] using And.intro hdx hdy
  · let t := (grad f).b / (grad f).a
    have hb : (grad f).b = (grad f).a * t := (mul_div_cancel₀ _ ha).symm
    rw [hb] at h₁ h₂
    have hc : (grad f).c = (grad f).a * t^2 := by
      apply mul_left_cancel₀ ha
      rw [← h₁]
      ring
    rw [hc] at h₂
    have hD : (grad f).d = (grad f).a * t^3 := by
      apply mul_left_cancel₀ ha
      rw [← h₂]
      ring
    rw [hb,hc,hD] at he hq
    refine ⟨!![1,t;0,1], by simp [Matrix.det_fin_two], ?_⟩
    change Stationary f 1 t
    constructor
    · apply mul_left_cancel₀ ha
      unfold dx
      linear_combination he
    · apply mul_left_cancel₀ ha
      unfold dy
      linear_combination hq

open Polynomial in
theorem grad_not_zero {B : Mat K} (h : Smooth B) (i : Fin 4) :
    grad (quarticOf B i) ≠ ⟨0,0,0,0,0⟩ := by
  intro hz
  obtain ⟨D,hD⟩ := h.2
  apply hD
  rw [tangent_eq, ← disc_eq _ i, disc_jet, map_quarticOf]
  have hel : (evalRingHom (0:K)).mapMatrix
      (Polynomial.C.mapMatrix B + (Polynomial.X : K[X]) • Polynomial.C.mapMatrix D) = B := by
    ext j k
    simp
  rw [hel, hz]
  simp

theorem stationary_rows {B : Mat K} (h : Smooth B) :
    ∃ g : Fin 4 → Orbit.Small K, (∀ i, (g i).det = 1) ∧
      ∀ i, Stationary (quarticOf B i) (g i 0 0) (g i 0 1) := by
  have hr (i : Fin 4) :=
    stationary_of_grad ((disc_eq B i).trans h.1) (grad_not_zero h i)
  choose g hg hs using hr
  exact ⟨g,hg,hs⟩

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.stationary_rows
