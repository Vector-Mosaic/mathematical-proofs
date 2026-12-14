import GQJacobi

noncomputable section
namespace PrimeTwists.Moment
open Complex
open scoped Classical Real

variable {n : ℕ} [NeZero n]

theorem e_natCast (k : ℕ) :
    ZMod.stdAddChar (k : ZMod n) = exp (2 * Real.pi * I * k / n) := by
  have h := ZMod.stdAddChar_coe (N := n) (k : ℤ)
  rw [Int.cast_natCast, Int.cast_natCast] at h
  exact h

private def classEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n :=
  ⟨fun i => i.val, fun x => ⟨x.val,x.val_lt⟩,
    fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), ZMod.natCast_zmod_val⟩

theorem zmod_sum_as_range (f : ZMod n → ℂ) :
    ∑ x, f x = ∑ k ∈ Finset.range n, f (k : ZMod n) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (classEquiv n) f).symm

theorem square_sum_as_range (n : ℕ) [NeZero n] :
    ∑ x : ZMod n, ZMod.stdAddChar (x^2) =
    ∑ k ∈ Finset.range n, exp (2 * Real.pi * I * k ^ 2 / n) := by
  rw [zmod_sum_as_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Nat.cast_pow, e_natCast, Nat.cast_pow]

#print axioms square_sum_as_range
end PrimeTwists.Moment
