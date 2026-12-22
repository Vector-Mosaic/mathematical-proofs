import QuarticTensor

/-! First jets of the hypercube discriminant and the standard nodal chart. -/

noncomputable section

open Matrix Polynomial

namespace TwoMarked.SingularFlags

open Orbit QuarticGap

variable {K : Type} [CommRing K]

def delta (B : Mat K) := disc (firstQuartic B)

def Centered (B : Mat K) : Prop :=
  B 0 0 = 0 ∧ B 2 0 = 0 ∧ B 1 0 = 0 ∧ B 0 2 = 0 ∧ B 0 1 = 0

def hessian (B : Mat K) : Mat K :=
  !![0,B 3 0,B 2 2,B 2 1;
     B 3 0,0,B 1 2,B 1 1;
     B 2 2,B 1 2,0,B 0 3;
     B 2 1,B 1 1,B 0 3,0]

def Pairs (B : Mat K) : Prop :=
  B 3 0 ≠ 0 ∧ B 2 2 ≠ 0 ∧ B 2 1 ≠ 0 ∧ B 1 2 ≠ 0 ∧ B 1 1 ≠ 0 ∧ B 0 3 ≠ 0

def jet (B D : Mat K) : Mat (DualNumber K) :=
  Matrix.of fun i j => ⟨B i j,D i j⟩

def tangent (B D : Mat K) := (delta (jet B D)).snd

def Smooth (B : Mat K) : Prop := delta B = 0 ∧ ∃ D, tangent B D ≠ 0

theorem map_delta {L : Type} [CommRing L] (φ : K →+* L) (B : Mat K) :
    φ (delta B) = delta (φ.mapMatrix B) := by
  rw [delta, map_disc, map_firstQuartic, delta]

def firstJet (K : Type) [CommRing K] : K[X] →+* DualNumber K where
  toFun P := ⟨P.eval 0, P.derivative.eval 0⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_mul' := by
    intro p q
    ext
    · exact eval_mul
    · change (derivative (p * q)).eval 0 =
        p.eval 0 * q.derivative.eval 0 + p.derivative.eval 0 * q.eval 0
      simp only [derivative_mul, eval_mul, eval_add, add_comm]

theorem firstJet_linear (a b : K) :
    firstJet K (Polynomial.C a + Polynomial.X * Polynomial.C b) = ⟨a, b⟩ := by
  apply TrivSqZeroExt.ext
  · change (Polynomial.C a + Polynomial.X * Polynomial.C b).eval 0 = a
    simp
  · change (derivative (Polynomial.C a + Polynomial.X * Polynomial.C b)).eval 0 = b
    simp [derivative_mul]

theorem tangent_eq (B D : Mat K) :
    tangent B D =
      ((delta (Polynomial.C.mapMatrix B + (Polynomial.X : K[X]) • Polynomial.C.mapMatrix D)).derivative.eval 0) := by
  change _ = (firstJet K (delta (Polynomial.C.mapMatrix B + (Polynomial.X : K[X]) • Polynomial.C.mapMatrix D))).snd
  rw [map_delta]
  have h : (firstJet K).mapMatrix (Polynomial.C.mapMatrix B + (Polynomial.X : K[X]) • Polynomial.C.mapMatrix D)
      = jet B D := by
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, firstJet_linear]
    rfl
  rw [h]
  rfl

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.tangent_eq
