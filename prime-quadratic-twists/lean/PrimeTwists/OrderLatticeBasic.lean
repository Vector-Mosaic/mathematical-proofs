module

public import PrimeTwists.LatticeExpansion

@[expose] public section

/-!
# The trace-zero lattice inside a definite order

The lattice is the trace-zero part of the sum of the scalar integers
and twice the order. Its half squared norm is the degree in the order.
The characteristic polynomial disallows a nonzero trace for an element
whose square is a negative integer.
-/

noncomputable section
namespace PrimeTwists
open LatticeTheta ZLattice Module

/-- An integral order and the even lattice of its trace-zero elements
that are scalar modulo two. -/
structure OrderLattice where
  R : Type
  [ring : Ring R]
  [char : CharZero R]
  [domain : NoZeroDivisors R]
  [fin : Fintype Rˣ]
  sizes : Fintype.card Rˣ = 2 ∨ Fintype.card Rˣ = 4 ∨ Fintype.card Rˣ = 6
  V : Type
  [norm : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  N : Submodule ℤ V
  [discrete : DiscreteTopology N]
  [full : IsZLattice ℝ N]
  hN : IsEven N
  ι : N →+ R
  inj : Function.Injective ι
  tr : R →+ ℤ
  deg : R → ℤ
  identity : ∀ y : R, y ^ 2 - (tr y : R) * y + (deg y : R) = 0
  range : ∀ y : R, (∃ x : N, ι x = y) ↔
    tr y = 0 ∧ ∃ (a : ℤ) (z : R), y = a • (1 : R) + (2 : ℕ) • z
  degree : ∀ x : N, deg (ι x) = (shellIndex x : ℤ)

attribute [instance] OrderLattice.ring OrderLattice.char OrderLattice.domain OrderLattice.fin
  OrderLattice.norm OrderLattice.inner OrderLattice.fd OrderLattice.discrete OrderLattice.full

namespace OrderLattice

variable (A : OrderLattice)

theorem trace_zero (x : A.N) : A.tr (A.ι x) = 0 :=
  ((A.range _).mp ⟨x, rfl⟩).1

theorem half (x : A.N) : ∃ (a : ℤ) (y : A.R), A.ι x = a • (1 : A.R) + (2 : ℕ) • y :=
  ((A.range _).mp ⟨x, rfl⟩).2

theorem square_of_trace_zero (z : A.R) (h : A.tr z = 0) :
    z ^ 2 = -(A.deg z : A.R) := by
  have e := A.identity z
  rw [h, Int.cast_zero, zero_mul, sub_zero] at e
  exact eq_neg_of_add_eq_zero_left e

theorem square (x : A.N) : A.ι x ^ 2 = -(shellIndex x : A.R) := by
  rw [A.square_of_trace_zero _ (A.trace_zero x), A.degree, Int.cast_natCast]

theorem shell_index {n : ℕ} (x : ↥(shellIndices A.hN n)) : shellIndex x.val = n := by
  change x.val ∈ (shellIndex : A.N → ℕ) ⁻¹' {n}
  rw [shellIndex_fiber A.hN]
  exact x.property

/-- A linear equation for a square root of a negative integer would
make an integer square negative, unless its leading coefficient vanishes. -/
theorem trace_of_square {n : ℕ} (hn : 0 < n) (z : A.R) (hz : z ^ 2 = -(n : A.R)) :
    A.tr z = 0 := by
  have h : (A.tr z : A.R) * z = ((A.deg z - n : ℤ) : A.R) := by
    have e := A.identity z
    rw [hz] at e
    rw [Int.cast_sub, Int.cast_natCast]
    calc
      _ = (A.deg z : A.R) - n - (-(n : A.R) - (A.tr z : A.R) * z + (A.deg z : A.R)) := by abel
      _ = _ := by rw [e, sub_zero]
  have e : (A.deg z - n : ℤ) ^ 2 = (A.tr z) ^ 2 * -(n : ℤ) := by
    apply Int.cast_injective (α := A.R)
    rw [Int.cast_pow, ← h, (Int.cast_commute (A.tr z) z).mul_pow, hz,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast]
  by_contra ht
  have hneg : (A.tr z) ^ 2 * -(n : ℤ) < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ht) (by omega)
  exact hneg.not_ge (e ▸ sq_nonneg _)

/-- A negative square root scalar modulo two lies on its prescribed shell. -/
theorem realize_half {n : ℕ} (hn : 0 < n) (z : A.R) (hz : z ^ 2 = -(n : A.R))
    (ht : ∃ (a : ℤ) (y : A.R), z = a • (1 : A.R) + (2 : ℕ) • y) :
    ∃ x : ↥(shellIndices A.hN n), A.ι x.val = z := by
  obtain ⟨x, rfl⟩ := (A.range z).mpr ⟨A.trace_of_square hn z hz, ht⟩
  have hx : shellIndex x = n :=
    Nat.cast_injective (R := A.R) (neg_injective ((A.square x).symm.trans hz))
  refine ⟨⟨x, ?_⟩, rfl⟩
  rw [mem_shellIndices, norm_sq_shellIndex A.hN, hx]

theorem realize {n : ℕ} (hn : 0 < n) (z : A.R) (hz : z ^ 2 = -(n : A.R))
    (ht : ∃ y : A.R, z = 2 * y - 1) :
    ∃ x : ↥(shellIndices A.hN n), A.ι x.val = z := by
  obtain ⟨y, rfl⟩ := ht
  exact A.realize_half hn _ hz ⟨-1, y, by rw [neg_one_smul, two_nsmul, two_mul, sub_eq_neg_add]⟩

#print axioms half
#print axioms square
#print axioms shell_index
#print axioms trace_of_square
#print axioms realize_half
#print axioms realize

end OrderLattice
end PrimeTwists
