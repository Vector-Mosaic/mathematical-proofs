module

public import PrimeTwists.OrderLatticeBasic
public import PrimeTwists.Orientations

@[expose] public section

/-!
# Odd norm shells and integral CM embeddings

On a shell of odd degree, the scalar part modulo two must be odd.
This realizes the integral half-generator of the quadratic order.
Conversely its trace-zero generator has the required negative square,
so every algebra homomorphism comes from exactly one lattice vector.
-/

noncomputable section
namespace PrimeTwists.OrderLattice

open LatticeTheta Orientations

variable (A : OrderLattice)

/-- If a trace-zero element in the lattice is twice an order element,
then the latter also has trace zero and its degree is a quarter as large. -/
theorem degree_of_double {x : A.N} {y : A.R} (he : A.ι x = 2 * y) :
    (shellIndex x : ℤ) = 4 * A.deg y := by
  have htr := A.trace_zero x
  rw [he, two_mul, map_add] at htr
  have ht : A.tr y = 0 := by omega
  have hs := A.square x
  rw [he, show (2 * y) ^ 2 = 4 * y ^ 2 by noncomm_ring,
    A.square_of_trace_zero _ ht, mul_neg, neg_inj] at hs
  apply Int.cast_injective (α := A.R)
  rw [Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, hs]

/-- Odd degree forces the scalar part to be odd. -/
theorem odd {x : A.N} (hx : Odd (shellIndex x)) :
    ∃ y : A.R, A.ι x = 2 * y - 1 := by
  obtain ⟨a, z, h⟩ := A.half x
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have he : A.ι x = 2 * (k • (1 : A.R) + z) := by
      rw [h, add_smul, two_nsmul, two_mul]
      abel
    have := A.degree_of_double he
    obtain ⟨j, hj⟩ := hx
    omega
  · refine ⟨k • (1 : A.R) + z + 1, ?_⟩
    rw [h, add_smul, one_smul, mul_smul, two_smul, two_nsmul, two_mul]
    abel

variable {n : ℕ} (hn : 0 < n) (c : ℤ)
  (hc : 1 - 4 * c = -(n : ℤ)) (hnegative : 1 - 4 * c < -4)

include hn hc hnegative in
theorem exists_equiv :
    ∃ e : ↥(shellIndices A.hN n) ≃ (CMOrder c →ₐ[ℤ] A.R),
      ∀ x, 2 * e x QuadraticAlgebra.omega - 1 = A.ι x.val := by
  have : IsDomain A.R := NoZeroDivisors.to_isDomain A.R
  have hnodd : Odd n := Nat.odd_iff.mpr (by omega)
  have he (x : ↥(shellIndices A.hN n)) :
      ∃! f : CMOrder c →ₐ[ℤ] A.R,
        Function.Injective f ∧ 2 * f QuadraticAlgebra.omega - 1 = A.ι x.val := by
    apply (integral_embedding_iff hnegative _).mp
    rw [A.square, A.shell_index x, hc, Int.cast_neg, Int.cast_natCast]
    exact ⟨rfl, A.odd (by rw [A.shell_index x]; exact hnodd)⟩
  choose F hF using fun x => (he x).exists
  have hi : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply A.inj
    rw [← (hF x).2, ← (hF y).2, h]
  have hs : Function.Surjective F := by
    intro f
    have hz : (2 * f QuadraticAlgebra.omega - 1) ^ 2 = -(n : A.R) := by
      have e := (trace_zero_relation c _).mpr (QuadraticAlgebra.lift.symm f).property
      rwa [hc, Int.cast_neg, Int.cast_natCast] at e
    obtain ⟨x, hx⟩ := A.realize hn _ hz ⟨_, rfl⟩
    exact ⟨x, (he x).unique (hF x) ⟨order_hom_injective hnegative f, hx.symm⟩⟩
  exact ⟨Equiv.ofBijective F ⟨hi, hs⟩, fun x => (hF x).2⟩

/-- The odd shell parametrizes the algebra embeddings of the quadratic
order of the given negative discriminant, without choosing orbits. -/
def equiv : ↥(shellIndices A.hN n) ≃ (CMOrder c →ₐ[ℤ] A.R) :=
  (A.exists_equiv hn c hc hnegative).choose

theorem equiv_omega (x : ↥(shellIndices A.hN n)) :
    2 * A.equiv hn c hc hnegative x QuadraticAlgebra.omega - 1 = A.ι x.val :=
  (A.exists_equiv hn c hc hnegative).choose_spec x

/-- Evaluation at the square root of the discriminant. -/
theorem equiv_apply (x : ↥(shellIndices A.hN n)) :
    A.equiv hn c hc hnegative x (2 * QuadraticAlgebra.omega - 1) = A.ι x.val := by
  rw [map_sub, map_mul, map_ofNat, map_one, A.equiv_omega]

#print axioms degree_of_double
#print axioms odd
#print axioms equiv
#print axioms equiv_omega
#print axioms equiv_apply

end PrimeTwists.OrderLattice
