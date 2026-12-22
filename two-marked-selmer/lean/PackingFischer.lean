import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Fischer pairing on homogeneous polynomials

At order k we sum over ordered strings of k partial derivatives, evaluated at
zero. Thus positivity is immediate and multiplication by Xᵢ has adjoint k∂ᵢ.
This yields a direct proof of spherical kernel positivity without integration. -/

noncomputable section
namespace TwoMarked.Packing
open MvPolynomial Finset

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ
abbrev Point (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def lin (x : Point n) : Poly n := ∑ i, C (x i) * X i
def rad (n : ℕ) : Poly n := ∑ i, (X i)^2
def dp (x y : Point n) : ℝ := ∑ i, x i * y i

def along (x : Point n) (p : Poly n) : Poly n := ∑ i, C (x i) * pderiv i p
def euler (p : Poly n) : Poly n := ∑ i, X i * pderiv i p
def lap (p : Poly n) : Poly n := ∑ i, pderiv i (pderiv i p)

def fisch : ℕ → Poly n → Poly n → ℝ
  | 0, p, q => constantCoeff p * constantCoeff q
  | k+1, p, q => ∑ i, fisch k (pderiv i p) (pderiv i q)

variable (k : ℕ) (p q r : Poly n)

theorem fisch_comm : fisch k p q = fisch k q p := by
  induction k generalizing p q with
  | zero => simp [fisch, mul_comm]
  | succ k ih =>
    simp only [fisch]
    exact sum_congr rfl fun _ _ => ih _ _

theorem fisch_nonneg : 0 ≤ fisch k p p := by
  induction k generalizing p with
  | zero => exact mul_self_nonneg (constantCoeff p)
  | succ k ih => exact sum_nonneg fun _ _ => ih _

theorem fisch_zero : fisch k 0 p = 0 := by
  induction k generalizing p <;> simp_all [fisch]

theorem fisch_add : fisch k (p+q) r = fisch k p r + fisch k q r := by
  induction k generalizing p q r with
  | zero => simp [fisch, add_mul]
  | succ k ih => simp only [fisch, map_add, ih, sum_add_distrib]

theorem fisch_sub : fisch k (p-q) r = fisch k p r - fisch k q r := by
  induction k generalizing p q r with
  | zero => simp [fisch, sub_mul]
  | succ k ih => simp only [fisch, map_sub, ih, sum_sub_distrib]

theorem fisch_C (a : ℝ) : fisch k (C a * p) q = a * fisch k p q := by
  induction k generalizing p q with
  | zero => simp [fisch, mul_assoc]
  | succ k ih =>
    simp only [fisch, pderiv_mul, pderiv_C, zero_mul, zero_add, ih, mul_sum]

theorem fisch_sum {ι : Type*} (s : Finset ι) (f : ι → Poly n) :
    fisch k (∑ i ∈ s, f i) p = ∑ i ∈ s, fisch k (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fisch_zero]
  | insert i s hi ih => rw [sum_insert hi, fisch_add, ih, sum_insert hi]

private theorem fisch_split (i : Fin n) (m : ℕ) :
    fisch (m+1) (X i * p) q = fisch m p (pderiv i q) +
      ∑ j, fisch m (X i * pderiv j p) (pderiv j q) := by
  rw [fisch]
  simp only [pderiv_mul, fisch_add, sum_add_distrib]
  congr 1
  rw [sum_eq_single i]
  · rw [pderiv_X_self, one_mul]
  · intro j _ h
    rw [pderiv_X_of_ne h.symm, zero_mul, fisch_zero]
  · simp

theorem fisch_X (i : Fin n) :
    fisch (k+1) (X i * p) q = (k+1 : ℝ) * fisch k p (pderiv i q) := by
  induction k generalizing p q with
  | zero => rw [fisch_split]; simp [fisch]
  | succ k ih =>
    rw [fisch_split, Nat.cast_succ]
    simp only [ih, ← mul_sum, pderiv_comm i]
    rw [fisch]
    ring

theorem fisch_lin (x : Point n) :
    fisch (k+1) (lin x * p) q = (k+1 : ℝ) * fisch k (along x q) p := by
  rw [lin, sum_mul, fisch_sum, along, fisch_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, fisch_C, fisch_X, fisch_C, fisch_comm k p]
  ring

theorem fisch_rad :
    fisch (k+2) (rad n * p) q = (k+2 : ℝ) * (k+1 : ℝ) * fisch k (lap q) p := by
  rw [rad, sum_mul, fisch_sum, lap, fisch_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sq, mul_assoc, fisch_X, fisch_X, fisch_comm k p, Nat.cast_succ]
  ring

end TwoMarked.Packing
