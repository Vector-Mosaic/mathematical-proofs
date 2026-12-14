import PrimeTwists.OrderTate
import Saturated

/-!
# The trace and characteristic equation from the Tate action

At primes away from m = 2Np the action of the order on the Tate module
has determinant equal to degree. An endomorphism that kills all the
r-torsion factors through multiplication by r. This implies surjectivity
on endomorphisms of the torsion plane by counting.
No choice of a real norm or a quadratic form is part of this input.
-/

noncomputable section
namespace PrimeTwists.Canonical
open Matrix Module
open scoped Classical

structure Order (m : ℕ) where
  R : Type
  [ring : Ring R]
  [char : CharZero R]
  basis : Basis (Fin 4) ℤ R
  hm : m ≠ 0
  deg : R → ℤ
  pos : ∀ y, y ≠ 0 → 0 < deg y
  rep : ∀ (r : ℕ) [Fact r.Prime], ¬ r ∣ m → R →+* Matrix (Fin 2) (Fin 2) ℤ_[r]
  det : ∀ (r : ℕ) [Fact r.Prime] (h : ¬ r ∣ m) (y : R), (rep r h y).det = (deg y : ℤ_[r])
  quotient : ∀ (r : ℕ) [Fact r.Prime] (h : ¬ r ∣ m) (x : R),
    PadicInt.toZMod.mapMatrix (rep r h x) = 0 → ∃ y, x = r • y

attribute [instance] Order.ring Order.char

namespace Order
variable {m r : ℕ} (A : Order m)

theorem full (r : ℕ) [Fact r.Prime] (h : ¬ r ∣ m) :
    Function.Surjective (PadicInt.toZMod.mapMatrix.comp (A.rep r h)) :=
  full_of_saturated A.basis _ (A.quotient r h)

include A in
theorem away : ∃ r : ℕ, r.Prime ∧ ¬ r ∣ m := by
  obtain ⟨r,h,hp⟩ := Nat.exists_infinite_primes (m+1)
  exact ⟨r,hp, fun hd => (Nat.not_succ_le_self m)
    (h.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero A.hm) hd))⟩

theorem zero : A.deg 0 = 0 := by
  obtain ⟨r,hr,h⟩ := A.away
  have : Fact r.Prime := ⟨hr⟩
  apply Int.cast_injective (α := ℤ_[r])
  rw [← A.det r h, map_zero, det_zero, Int.cast_zero]

theorem one : A.deg 1 = 1 := by
  obtain ⟨r,hr,h⟩ := A.away
  have : Fact r.Prime := ⟨hr⟩
  apply Int.cast_injective (α := ℤ_[r])
  rw [← A.det r h, map_one, det_one, Int.cast_one]

theorem mul (x y : A.R) : A.deg (x*y) = A.deg x * A.deg y := by
  obtain ⟨r,hr,h⟩ := A.away
  have : Fact r.Prime := ⟨hr⟩
  apply Int.cast_injective (α := ℤ_[r])
  rw [← A.det r h, map_mul, det_mul, A.det, A.det, Int.cast_mul]

instance domain : NoZeroDivisors A.R where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y h
    by_contra! hx
    have hp := mul_pos (A.pos x hx.1) (A.pos y hx.2)
    rw [← A.mul, h, A.zero] at hp
    exact lt_irrefl _ hp

theorem unit (u : A.Rˣ) : A.deg u = 1 := by
  have h : A.deg u ∣ 1 := ⟨A.deg ↑u⁻¹, by rw [← A.mul, Units.mul_inv, A.one]⟩
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one h) with h | h
  · exact h
  · have := A.pos u u.ne_zero
    omega

theorem faithful [Fact r.Prime] (h : ¬ r ∣ m) : Function.Injective (A.rep r h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  by_contra hn
  have he := (A.det r h y).symm
  rw [hy, det_zero, Int.cast_eq_zero] at he
  exact (A.pos y hn).ne' he

def traceValue (y : A.R) := 1 + A.deg y - A.deg (1 - y)

theorem traceValue_cast [Fact r.Prime] (h : ¬ r ∣ m) (y : A.R) :
    (A.rep r h y).trace = (A.traceValue y : ℤ_[r]) := by
  rw [traceValue, Int.cast_sub, Int.cast_add, Int.cast_one, ← A.det r h,
    ← A.det r h, map_sub, map_one]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

def tr : A.R →+ ℤ where
  toFun := A.traceValue
  map_zero' := by simp [traceValue, A.zero, A.one]
  map_add' := by
    intro x y
    obtain ⟨r,hr,h⟩ := A.away
    have : Fact r.Prime := ⟨hr⟩
    apply Int.cast_injective (α := ℤ_[r])
    rw [Int.cast_add, ← A.traceValue_cast h, ← A.traceValue_cast h, ← A.traceValue_cast h,
      map_add, trace_add]

theorem trace [Fact r.Prime] (h : ¬ r ∣ m) (y : A.R) :
    (A.rep r h y).trace = (A.tr y : ℤ_[r]) := A.traceValue_cast h y

theorem tr_one : A.tr 1 = 2 := by
  change A.traceValue 1 = _
  simp [traceValue, A.one, A.zero]

theorem diff (y : A.R) : A.deg (1-y) = 1 - A.tr y + A.deg y := by
  change _ = 1 - A.traceValue y + _
  unfold traceValue
  ring

theorem cyclic (x y : A.R) : A.tr (x*y) = A.tr (y*x) := by
  obtain ⟨r,hr,h⟩ := A.away
  have : Fact r.Prime := ⟨hr⟩
  apply Int.cast_injective (α := ℤ_[r])
  rw [← A.trace h, ← A.trace h, map_mul, map_mul, trace_mul_comm]

private theorem cayley {K : Type} [CommRing K] (Y : Matrix (Fin 2) (Fin 2) K)
    (a b : ℤ) (ha : Y.trace = (a : K)) (hb : Y.det = (b : K)) :
    Y^2 - (a : Matrix (Fin 2) (Fin 2) K)*Y + b = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.intCast_apply, ← ha, ← hb,
      Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem identity (y : A.R) : y^2 - (A.tr y : A.R)*y + (A.deg y : A.R) = 0 := by
  obtain ⟨r,hr,h⟩ := A.away
  have : Fact r.Prime := ⟨hr⟩
  apply A.faithful h
  rw [map_add, map_sub, map_mul, map_pow, map_intCast, map_intCast, map_zero]
  exact cayley _ _ _ (A.trace h y) (A.det r h y)

#print axioms identity
#print axioms unit
end Order
end PrimeTwists.Canonical
