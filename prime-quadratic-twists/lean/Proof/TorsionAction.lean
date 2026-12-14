import PrimeTwists.LevelPairs

/-!
# From the half-generator and the alternating pairing to orbit transport

The isogeny acts linearly in fixed symplectic coordinates. Its commutation
with the integral generator yields commutation with twice that generator
minus one. Its multiplier on the pairing determines the determinant.
-/

noncomputable section
namespace PrimeTwists.Canonical

open scoped OrderTate
open Orientations Matrix

variable {B : ShortCurve} {p : ℕ} [Fact p.Prime] {s : Fibre B p}
    {n : ℕ} {δ : ℤ} {M : ReductionModel n δ s} {m : ℕ}

/-- A reduced torsion map in the source and target symplectic coordinates,
intertwining the integral half-generators and scaling the pairing by degree. -/
structure TorsionMap (F : Fundamental δ m) (o o' : M.Orbits m)
    (j : ↥δ.natAbs.primeFactors) (h : ℤ) where
  f : Plane j.val →ₗ[ZMod j.val] Plane j.val
  intertwines : ∀ v,
    (M.tate o'.1 j).red (F.embedding (M.A o'.1) o'.2.out QuadraticAlgebra.omega) *ᵥ f v =
      f ((M.tate o.1 j).red (F.embedding (M.A o.1) o.2.out QuadraticAlgebra.omega) *ᵥ v)
  similitude : ∀ v w, OrderTate.form j.val (f v) (f w) =
    (h : ZMod j.val) * OrderTate.form j.val v w

namespace TorsionMap

variable {F : Fundamental δ m} {o o' : M.Orbits m} {j : ↥δ.natAbs.primeFactors}
    {h : ℤ} (T : TorsionMap F o o' j h)

theorem determinant : T.f.toMatrix'.det = (h : ZMod j.val) := by
  have he := OrderTate.form_mul j.val T.f.toMatrix' ![1, 0] ![0, 1]
  rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, T.similitude] at he
  simpa [OrderTate.form_apply] using he.symm

theorem commutes :
    (M.tate o'.1 j).red ((M.A o'.1).ι o'.2.out.val) * T.f.toMatrix' =
    T.f.toMatrix' * (M.tate o.1 j).red ((M.A o.1).ι o.2.out.val) := by
  have hi :
      (M.tate o'.1 j).red (F.embedding (M.A o'.1) o'.2.out QuadraticAlgebra.omega) *
        T.f.toMatrix' =
      T.f.toMatrix' *
        (M.tate o.1 j).red (F.embedding (M.A o.1) o.2.out QuadraticAlgebra.omega) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec, T.intertwines]
  rw [F.omega o'.2.out, F.omega o.2.out]
  simp only [two_mul, map_sub, map_add, map_one, sub_mul, mul_sub, one_mul, mul_one,
    add_mul, mul_add, hi]

/-- A degree coprime to the fixed discriminant acts by a unit on each
selected torsion plane. No separate invertibility premise is needed. -/
def matrix (hg : Int.gcd δ h = 1) : M.MatrixWitness o o' j h where
  f := T.f.toMatrix'
  hint := T.commutes
  hdet := T.determinant
  hne := by
    rw [T.determinant, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    intro hd
    have hj := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors j.property) hd
    change δ.natAbs.gcd h.natAbs = 1 at hg
    rw [hg] at hj
    exact (Nat.prime_of_mem_primeFactors j.property).not_dvd_one hj

end TorsionMap

#print axioms TorsionMap.determinant
#print axioms TorsionMap.commutes
#print axioms TorsionMap.matrix

end PrimeTwists.Canonical
