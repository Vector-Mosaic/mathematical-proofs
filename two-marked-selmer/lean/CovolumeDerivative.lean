import CovolumeTransition

/-!
# Determinant of the Iwasawa transition

Only the entries ∂x/∂f, ∂y/∂h and ∂θ/∂e contribute to the determinant.
Their product is (−1/a)(−2y/a)/(1+e²) = 2y².
-/
noncomputable section
open Matrix Set Real MeasureTheory
namespace TwoMarked.Covolume

def basisForm (i : Fin 3) : Triple →L[ℝ] ℝ := ContinuousLinearMap.proj i

def dy (a e : ℝ) : Triple →L[ℝ] ℝ :=
  (-((a^2*(1+e^2))^2)⁻¹) •
    (a^2 • ((2 • e^(2-1:ℕ)) • basisForm 1) +
    (1+e^2) • ((2 • a^(2-1:ℕ)) • basisForm 0))

def dx (a e f : ℝ) : Triple →L[ℝ] ℝ :=
  -(f • ((-(a^2)⁻¹) • basisForm 0) + a⁻¹ • basisForm 2) -
    (e • dy a e + yHeight a e • basisForm 1)

def dt (e : ℝ) : Triple →L[ℝ] ℝ := (1/(1+e^2)) • basisForm 1

def derivative (z : Triple) : Triple →L[ℝ] Triple :=
  ContinuousLinearMap.pi ![dx (1+z 0) (z 1) (z 2),dy (1+z 0) (z 1),dt (z 1)]

theorem derivative_spec {z : Triple} (h : 0 < 1 + z 0) :
    HasFDerivAt transition (derivative z) z := by
  have hp (i : Fin 3) : HasFDerivAt (fun z : Triple => z i) (basisForm i) z :=
    (basisForm i).hasFDerivAt
  have ha := (hp 0).const_add (1:ℝ)
  have hu := (ha.pow 2).fun_mul (((hp 1).pow 2).const_add (1:ℝ))
  have hv := (hasDerivAt_inv (show (1+z 0)^2 * (1+z 1^2) ≠ 0 by positivity)).comp_hasFDerivAt z hu
  have hy : HasFDerivAt (fun w => yHeight (1+w 0) (w 1)) (dy (1+z 0) (z 1)) z := hv
  have hi := (hasDerivAt_inv h.ne').comp_hasFDerivAt z ha
  have hx := ((hp 2).fun_mul hi).neg.fun_sub ((hp 1).fun_mul hy)
  have ht := ((Real.hasDerivAt_arctan (z 1)).comp_hasFDerivAt z (hp 1)).sub_const (π/2)
  refine hasFDerivAt_pi.mpr ?_
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact ht

theorem determinant (z : Triple) (h : 0 < 1 + z 0) :
    (derivative z).det = 2 * (transition z 1)^2 := by
  change LinearMap.det (derivative z).toLinearMap = _
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, derivative, dx, dy, dt, basisForm, yHeight,
    transition]
  field_simp

end TwoMarked.Covolume
