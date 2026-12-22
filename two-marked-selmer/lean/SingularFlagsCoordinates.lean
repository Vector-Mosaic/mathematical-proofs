import SingularFlagsRoot

/-! Change of coordinates at the two first coefficients of each quartic. -/

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap Polynomial

variable {K : Type} [Field K]

theorem quartic_derivative (f : Q K) (x y : K[X]) :
    (QuarticGap.eval (f.map Polynomial.C) x y).derivative.eval 0 =
      dx f (x.eval 0) (y.eval 0) * x.derivative.eval 0 +
      dy f (x.eval 0) (y.eval 0) * y.derivative.eval 0 := by
  simp [QuarticGap.eval, Q.map, dx, dy, derivative_mul, derivative_pow]
  ring

theorem factor_one {K : Type} [CommRing K] {g : Fin 4 → Orbit.Small K} (hg : ∀ i, (g i).det = 1) : factor g = 1 := by
  simp [Orbit.factor, hg]

theorem differential_transform {g : Fin 4 → Orbit.Small K}
    (hg : ∀ i, (g i).det = 1) (B : Mat K) (i : Fin 4) (x y u v : K) :
    dx (quarticOf B i) (sub₀ (g i) x y) (sub₁ (g i) x y) * sub₀ (g i) u v +
      dy (quarticOf B i) (sub₀ (g i) x y) (sub₁ (g i) x y) * sub₁ (g i) u v =
      dx (quarticOf (transform g B) i) x y * u + dy (quarticOf (transform g B) i) x y * v := by
  let Gm := fun i => (Polynomial.C : K →+* K[X]).mapMatrix (g i)
  have hg' (j) : (Gm j).det = 1 := by
    rw [show Gm j = (Polynomial.C : K →+* K[X]).mapMatrix (g j) by rfl,
      ← RingHom.map_det, hg, map_one]

  have h := transforms_quarticOf Gm (Polynomial.C.mapMatrix B) (factor_one hg') i
    (Polynomial.C x + Polynomial.C u * X) (Polynomial.C y + Polynomial.C v * X)
  rw [hg', one_pow, one_mul, ← map_quarticOf, show transform Gm (Polynomial.C.mapMatrix B)
    = Polynomial.C.mapMatrix (transform g B) by rw [map_transform], ← map_quarticOf] at h
  have h' := congrArg (fun P : K[X] => P.derivative.eval 0) h
  rw [quartic_derivative, quartic_derivative] at h'
  simpa [Gm, derivative_mul, sub₀, sub₁] using h'

theorem stationary_forward {g : Fin 4 → Orbit.Small K}
    (hg : ∀ i, (g i).det = 1) {B : Mat K} {i : Fin 4} {x y : K}
    (h : Stationary (quarticOf B i) (sub₀ (g i) x y) (sub₁ (g i) x y)) :
    Stationary (quarticOf (transform g B) i) x y := by
  constructor
  · simpa [h.1,h.2] using (differential_transform hg B i x y 1 0).symm
  · simpa [h.1,h.2] using (differential_transform hg B i x y 0 1).symm

def Aligned (B : Mat K) : Prop := ∀ i, (quarticOf B i).a = 0 ∧ (quarticOf B i).b = 0

theorem aligned_of_rows (h2 : (2:K) ≠ 0) {g : Fin 4 → Orbit.Small K}
    (hg : ∀ i, (g i).det = 1) {B : Mat K}
    (hr : ∀ i, Stationary (quarticOf B i) (g i 0 0) (g i 0 1)) :
    Aligned (transform g B) := by
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by ring]
    exact mul_ne_zero h2 h2
  intro i
  have h : Stationary (quarticOf B i) (sub₀ (g i) 1 0) (sub₁ (g i) 1 0) := by
    simpa [sub₀, sub₁] using hr i
  simpa [Stationary,dx,dy,h4] using stationary_forward hg h

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.aligned_of_rows
