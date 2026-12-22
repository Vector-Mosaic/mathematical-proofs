import NodalLiftAxis
import NodalLiftAlign
import QuarticGapNode

/-! # The discriminant measures the centered constant

A polynomial with a simple zero at the origin has the same p-adic
norm as its argument throughout the zero residue class. Applying this
to the discriminant pencil also controls the four covariant quartics. -/

noncomputable section
namespace TwoMarked.NodalLift
open Orbit SingularFlags QuarticGap Matrix
open Polynomial hiding eval

variable {p : ℕ} [Fact p.Prime]

theorem eval_unit {x : ℤ_[p]} (hx : PadicInt.toZMod x = 0)
    {f : ℤ_[p][X]} (hf : IsUnit (f.eval 0)) : IsUnit (f.eval x) := by
  rw [← red_unit, ← eval_map_apply, hx]
  rw [← red_unit, ← eval_map_apply, map_zero] at hf
  exact hf

theorem eval_norm_le (x : ℤ_[p]) {f : ℤ_[p][X]} (hf : f.eval 0 = 0) : ‖f.eval x‖ ≤ ‖x‖ := by
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans hf)
  rw [hq, eval_mul, eval_X, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)

theorem eval_norm_eq {x : ℤ_[p]} (hx : PadicInt.toZMod x = 0)
    {f : ℤ_[p][X]} (hf : f.eval 0 = 0) (hu : IsUnit (f.derivative.eval 0)) :
    ‖f.eval x‖ = ‖x‖ := by
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans hf)
  have hu' : IsUnit (q.eval 0) := by simpa [hq,derivative_mul] using hu
  rw [hq, eval_mul, eval_X, norm_mul, PadicInt.isUnit_iff.mp (eval_unit hx hu'), mul_one]

/-- View an integral tensor as a p-adic tensor. -/
def asPadic (B : Mat ℤ_[p]) : Mat ℚ_[p] := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix B

theorem asPadic_integral (B : Mat ℤ_[p]) : LocalLift.integral (asPadic B) :=
  fun i j => (B i j).property

theorem const_norm {B : Mat ℤ_[p]} (hs : singles B = 0)
    (hz : PadicInt.toZMod (B 0 0) = 0)
    (hu : IsUnit ((delta (axis B)).derivative.eval 0)) (i : Fin 4) :
    ‖disc (quarticOf (asPadic B) i)‖ = ‖B 0 0‖ := by
  rw [disc_eq, asPadic, ← map_delta]
  have hd : (delta (axis B)).eval (B 0 0) = delta B := by
    change evalRingHom (B 0 0) _ = _
    rw [map_delta, at_constant]
  change ‖delta B‖ = _
  rw [← hd]
  exact eval_norm_eq hz (axis_delta_zero hs) hu

private theorem quartic_shape {x : ℤ_[p]} (hx : PadicInt.toZMod x = 0)
    {f : Q ℤ_[p][X]} (ha : f.a.eval 0 = 0) (hb : f.b.eval 0 = 0)
    (hc : IsUnit (f.c.eval 0)) (hs : IsUnit (f.d.eval 0 ^ 2 - 4 * f.c.eval 0 * f.e.eval 0))
    (hd : ‖disc ((f.map (evalRingHom x)).map (algebraMap ℤ_[p] ℚ_[p]))‖ = ‖x‖) :
    QuarticGap.Centered ((f.map (evalRingHom x)).map (algebraMap ℤ_[p] ℚ_[p])) := by
  have hm : ‖x‖ < 1 := (red_small x).mp hx
  refine ⟨(eval_norm_le x ha).trans_lt hm, ?_, ?_, ?_, hd.trans_lt hm⟩
  · rw [hd]
    exact eval_norm_le x hb
  · exact PadicInt.isUnit_iff.mp (eval_unit hx hc)
  · have h : IsUnit ((f.d^2 - 4 * f.c * f.e).eval 0) := by simpa [eval_pow] using hs
    have h₁ := PadicInt.isUnit_iff.mp (eval_unit hx h)
    rw [PadicInt.norm_def] at h₁
    have h₄ : ((4 : ℤ_[p]) : ℚ_[p]) = 4 := map_ofNat (algebraMap ℤ_[p] ℚ_[p]) 4
    simpa [Q.map, h₄] using h₁

theorem quartic_centered {B : Mat ℤ_[p]} (hs : singles B = 0)
    (hz : PadicInt.toZMod (B 0 0) = 0)
    (hu : IsUnit ((delta (axis B)).derivative.eval 0)) (i : Fin 4) :
    QuarticGap.Centered (quarticOf (asPadic B) i) := by
  obtain ⟨ha,hb⟩ := axis_ab hs i
  obtain ⟨hc,hr⟩ := axis_shape hs hu i
  have hq : quarticOf (asPadic B) i =
      ((quarticOf (axis B) i).map (evalRingHom (B 0 0))).map (algebraMap ℤ_[p] ℚ_[p]) := by
    rw [map_quarticOf, at_constant, map_quarticOf]
    rfl
  rw [hq]
  exact quartic_shape hz ha hb hc hr (by rw [← hq]; exact const_norm hs hz hu i)

end TwoMarked.NodalLift
