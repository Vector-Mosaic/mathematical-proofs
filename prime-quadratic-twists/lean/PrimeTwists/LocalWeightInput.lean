module

public import PrimeTwists.LocalWeight
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

/-!
# Torsion-plane signs from integral local matrices

At r dividing the squarefree discriminant exactly once, a retained norm
is divisible by r and not by r². We transfer this assertion to ℤ_[r].
The trace-zero matrix lemma then proves the two geometric action properties
required by `SignData` for every retained vector, including those whose
degree divided by the absolute discriminant is not squarefree.
-/

namespace PrimeTwists

open Orientations LatticeTheta

noncomputable section

/-- The local linear action in an integral basis. Its determinant is the
degree, which on the even trace lattice is half the squared norm. -/
structure SignInput {H : Type} [CommGroup H] (D : Prescription GQ H) (δ : ℤ)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (N : Submodule ℤ V) where
  J : Type
  [indices : Fintype J]
  r : J → ℕ
  [primes : ∀ j, Fact (r j).Prime]
  index : J ≃ ↥δ.natAbs.primeFactors
  hr : ∀ j, r j = (index j).val
  B : ∀ j, LinearMap.BilinForm (ZMod (r j)) (Plane (r j))
  alt : ∀ j, (B j).IsAlt
  nd : ∀ j, (B j).Nondegenerate
  X : ∀ j, N →+ Matrix (Fin 2) (Fin 2) ℤ_[r j]
  tr : ∀ j x, (X j x).trace = 0
  det : ∀ j x, (X j x).det = (shellIndex x : ℤ_[r j])

attribute [instance] SignInput.indices SignInput.primes

namespace SignInput

variable {H : Type} [CommGroup H] {D : Prescription GQ H} {δ : ℤ}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {N : Submodule ℤ V}
    (S : SignInput D δ N)

/-- Reduce modulo r and act on column vectors in the chosen torsion basis. -/
def red (j : S.J) : N →+ (Plane (S.r j) →ₗ[ZMod (S.r j)] Plane (S.r j)) where
  toFun x := Matrix.toLin' (PadicInt.toZMod.mapMatrix (S.X j x))
  map_zero' := by rw [map_zero, map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add, map_add]

theorem prime_dvd (j : S.J) : S.r j ∣ δ.natAbs := by
  rw [S.hr]
  exact Nat.dvd_of_mem_primeFactors (S.index j).property

/-- Exact divisibility follows from squarefreeness of the fixed factor
and coprimality of the variable factor to the prescription modulus. -/
theorem exact_order (hs : Squarefree δ.natAbs) (hD : δ.natAbs ∣ D.M)
    (j : S.J) (x : N) (hx : useful D δ.natAbs x) :
    S.r j ∣ shellIndex x ∧ ¬ S.r j ^ 2 ∣ shellIndex x := by
  obtain ⟨n, hn, he⟩ := hx
  rw [he]
  refine ⟨dvd_mul_of_dvd_left (S.prime_dvd j) _, ?_⟩
  intro h
  have hpn := hs.dvd_of_squarefree_of_mul_dvd_mul_right (by rwa [← sq] : S.r j * S.r j ∣ δ.natAbs * n)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨S.r j, (S.primes j).out, hpn, (S.prime_dvd j).trans hD⟩) hn.1

theorem reduction_kernel {r : ℕ} [Fact r.Prime] (y : ℤ_[r]) :
    PadicInt.toZMod y = 0 ↔ (r : ℤ_[r]) ∣ y := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

theorem pow_dvd_cast {r : ℕ} [Fact r.Prime] (k n : ℕ) :
    (r : ℤ_[r]) ^ k ∣ (n : ℤ_[r]) ↔ r ^ k ∣ n := by
  rw [← Int.cast_natCast n, PadicInt.pow_p_dvd_int_iff, ← Nat.cast_pow, Int.natCast_dvd_natCast]

theorem det_order (hs : Squarefree δ.natAbs) (hD : δ.natAbs ∣ D.M)
    (j : S.J) (x : N) (hx : useful D δ.natAbs x) :
    (S.r j : ℤ_[S.r j]) ∣ (S.X j x).det ∧
      ¬ (S.r j : ℤ_[S.r j]) ^ 2 ∣ (S.X j x).det := by
  rw [S.det, pow_dvd_cast]
  obtain ⟨h, h'⟩ := S.exact_order hs hD j x hx
  exact ⟨Nat.cast_dvd_cast h, h'⟩

/-- The reduced operator is square-zero and has a vector off its kernel.
No choice of a compatible vector as x varies is needed. -/
theorem reduction (hs : Squarefree δ.natAbs) (hD : δ.natAbs ∣ D.M)
    (j : S.J) (x : N) (hx : useful D δ.natAbs x) :
    (∀ v, S.red j x (S.red j x v) = 0) ∧ ∃ v, S.red j x v ≠ 0 := by
  obtain ⟨h, h'⟩ := S.det_order hs hD j x hx
  exact reduced_nilpotent (S.r j : ℤ_[S.r j]) PadicInt.toZMod reduction_kernel
    (S.X j x) (S.tr j x) h h'

/-- Construct the torsion data used by the weighted theta series from
the additive integral matrix actions and fixed Weil forms. -/
abbrev data (hs : Squarefree δ.natAbs) (hD : δ.natAbs ∣ D.M) : SignData D δ N where
  J := S.J
  r := S.r
  index := S.index
  hr := S.hr
  B := S.B
  alt := S.alt
  nd := S.nd
  red := S.red
  nil j x hx := (S.reduction hs hD j x hx).1
  outside j x hx := (S.reduction hs hD j x hx).2

theorem torsion_action (hs : Squarefree δ.natAbs) (hD : δ.natAbs ∣ D.M)
    (x : N) (hx : useful D δ.natAbs x) (j : S.J) :
    ((S.data hs hD).torsion x hx j).x =
      Matrix.toLin' (PadicInt.toZMod.mapMatrix (S.X j x)) := rfl

theorem torsion_form (hs : Squarefree δ.natAbs) (hD : δ.natAbs ∣ D.M)
    (x : N) (hx : useful D δ.natAbs x) (j : S.J) :
    ((S.data hs hD).torsion x hx j).B = S.B j := rfl

end SignInput

end

#print axioms SignInput.exact_order
#print axioms SignInput.reduction_kernel
#print axioms SignInput.pow_dvd_cast
#print axioms SignInput.det_order
#print axioms SignInput.reduction
#print axioms SignInput.data
#print axioms SignInput.torsion_action
#print axioms SignInput.torsion_form

end PrimeTwists
