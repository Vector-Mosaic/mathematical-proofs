import NodalLiftNewton
import SingularFlagsCenter
import SingularFlagsUniversal

/-! # The constant direction at the singular flag

Replace the constant entry by X. At X = 0 every covariant quartic
has vanishing leading and linear coefficients. The common discriminant
thus vanishes. Its derivative in X also detects the ordinary double root
and the separability of the remaining roots in each of the four slots. -/

noncomputable section
namespace TwoMarked.NodalLift
open Orbit SingularFlags QuarticGap Matrix
open Polynomial hiding eval

variable {R : Type} [CommRing R]

/-- The line along which only the constant varies. -/
def axis (B : Mat R) : Mat R[X] :=
  C.mapMatrix (B - B 0 0 • Matrix.single 0 0 1) +
    (X : R[X]) • C.mapMatrix (Matrix.single 0 0 1)

theorem eval_axis (B : Mat R) (t : R) :
    (evalRingHom t).mapMatrix (axis B) =
      B - B 0 0 • Matrix.single 0 0 1 + t • Matrix.single 0 0 1 := by
  ext i j
  simp [axis, Matrix.single_apply]
  split <;> simp

theorem at_constant (B : Mat R) : (evalRingHom (B 0 0)).mapMatrix (axis B) = B := by
  rw [eval_axis, sub_add_cancel]

theorem centered_axis {B : Mat R} (h : singles B = 0) :
    SingularFlags.Centered ((evalRingHom 0).mapMatrix (axis B)) := by
  rw [eval_axis]
  simpa [SingularFlags.Centered, Matrix.single_apply] using (singles_eq_zero_iff B).mp h

theorem centered_orient {B : Mat R} (h : SingularFlags.Centered B) (i : Fin 4) :
    SingularFlags.Centered (QuarticGap.orient B i) := by
  rcases h with ⟨h₀,h₁,h₂,h₃,h₄⟩
  fin_cases i <;> simp [SingularFlags.Centered, QuarticGap.orient, swapPair, h₀,h₁,h₂,h₃,h₄]

theorem axis_ab {B : Mat R} (h : singles B = 0) (i : Fin 4) :
    (quarticOf (axis B) i).a.eval 0 = 0 ∧ (quarticOf (axis B) i).b.eval 0 = 0 := by
  have ht := centered_ab (centered_orient (centered_axis h) i)
  change (quarticOf ((evalRingHom 0).mapMatrix (axis B)) i).a = 0 ∧
    (quarticOf ((evalRingHom 0).mapMatrix (axis B)) i).b = 0 at ht
  rw [← map_quarticOf] at ht
  exact ht

theorem axis_delta_zero {B : Mat R} (h : singles B = 0) :
    (delta (axis B)).eval 0 = 0 := by
  obtain ⟨ha,hb⟩ := axis_ab h 0
  rw [← disc_eq (axis B) 0]
  simp [disc, ha, hb]

theorem axis_reduce {S : Type} [CommRing S] (φ : R →+* S) {B : Mat R} (hz : φ (B 0 0) = 0) :
    Polynomial.map φ (delta (axis B)) = delta
      (C.mapMatrix (φ.mapMatrix B) + (X : S[X]) • C.mapMatrix (Matrix.single 0 0 1)) := by
  change Polynomial.mapRingHom φ _ = _
  rw [map_delta]
  congr 1
  apply Matrix.ext
  intro i j
  simp [axis, Matrix.single_apply]
  split <;> simp [hz]

/-- The derivative of the discriminant along this integral pencil reduces
to the given first jet in the constant direction. -/
theorem axis_tangent {S : Type} [CommRing S] (φ : R →+* S) {B : Mat R} (hz : φ (B 0 0) = 0) :
    φ ((delta (axis B)).derivative.eval 0) =
      tangent (φ.mapMatrix B) (Matrix.single 0 0 1) := by
  rw [← eval_map_apply, map_zero, ← derivative_map, axis_reduce φ hz, tangent_eq]

theorem axis_shape {B : Mat R} (h : singles B = 0)
    (ht : IsUnit ((delta (axis B)).derivative.eval 0)) (i : Fin 4) :
    let f := quarticOf (axis B) i
    IsUnit (f.c.eval 0) ∧ IsUnit (f.d.eval 0 ^ 2 - 4 * f.c.eval 0 * f.e.eval 0) := by
  obtain ⟨ha,hb⟩ := axis_ab h i
  rw [← disc_eq (axis B) i, disc_derivative ha hb, IsUnit.mul_iff, IsUnit.mul_iff,
    isUnit_pow_iff (by decide : 3 ≠ 0)] at ht
  exact ⟨ht.1.2,ht.2⟩

end TwoMarked.NodalLift
