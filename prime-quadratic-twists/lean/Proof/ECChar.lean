import ECBase
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

/-!
# Degrees in an imaginary quadratic order

The conjugate factors have a scalar product. Their sum and difference
also have known degrees, so the parallelogram law determines the two
degrees without a choice of auxiliary prime.
-/

namespace PrimeTwists.Elliptic
open TauCeti Isogeny

section
variable {K : Type} [Field K] {W : WeierstrassCurve K} [W.IsElliptic]

private theorem scalar_degree (a : ℤ) :
    ((a : Endo W).degree : ℤ) = a ^ 2 := by
  rw [← mul_one (a : Endo W), ← zsmul_eq_mul, Hom.degree_zsmul, Hom.one_def,
    Hom.degree_id, mul_one, Nat.cast_pow, Int.natAbs_sq]

private theorem product_degree (x y : Endo W) {d : ℤ} (h : x * y = (d : Endo W)) :
    (x.degree : ℤ) * y.degree = d ^ 2 := by
  rw [← Nat.cast_mul, ← Hom.degree_comp, ← Hom.mul_def, h, scalar_degree]

private theorem parallelogram (x y : Endo W) :
    ((x+y).degree : ℤ) + (x-y).degree = 2 * ((x.degree : ℤ) + y.degree) := by
  let Q := Hom.degreeForm W.toAffine W.toAffine
  change Q (x+y) + Q (x-y) = 2 * (Q x + Q y)
  rw [sub_eq_add_neg, QuadraticMap.map_add Q x y, QuadraticMap.map_add Q x (-y),
    QuadraticMap.map_neg, ← QuadraticMap.polarBilin_apply_apply,
    ← QuadraticMap.polarBilin_apply_apply, map_neg]
  ring

private theorem discriminant_degree {c : ℤ} (hc : 0 < c) (z : Endo W)
    (hz : z * z = z - (c : Endo W)) :
    ((2 * z - 1).degree : ℤ) = 4 * c - 1 := by
  have h : (2 * z - 1) * (2 * z - 1) = ((1 - 4*c : ℤ) : Endo W) := by
    rw [show (2 * z - 1) * (2 * z - 1) = 4 * (z * z) - 4*z + 1 by noncomm_ring, hz,
      Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_ofNat]
    noncomm_ring
  have he := product_degree _ _ h
  apply (sq_eq_sq₀ (by positivity) (by omega)).mp
  rw [sq, he]
  ring

end

/-- The degree of an integral translate of a root of X² − X + c equals its quadratic norm. -/
theorem quadratic_degree {K : Type} [Field K] [IsAlgClosed K]
    {W : WeierstrassCurve K} [W.IsElliptic] {c : ℤ} (hc : 0 < c) (z : Endo W)
    (hz : z * z = z - (c : Endo W)) (a : ℤ) :
    ((z - (a : Endo W)).degree : ℤ) = a^2 - a + c := by
  let x := z - (a : Endo W)
  let y := z - 1 + (a : Endo W)
  have hp : x * y = ((-(a ^ 2 - a + c) : ℤ) : Endo W) := by
    unfold x y
    rw [sub_mul, mul_add, mul_sub, hz, (Int.cast_commute a z).eq.symm,
      Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_pow]
    noncomm_ring
  have hprod := product_degree x y hp
  rw [neg_sq] at hprod
  have hs : x + y = 2 * z - 1 := by unfold x y; rw [two_mul]; abel
  have hd : x - y = ((1 - 2*a : ℤ) : Endo W) := by
    unfold x y
    rw [Int.cast_sub, Int.cast_one, Int.cast_mul, Int.cast_ofNat, two_mul]
    abel
  have hsum := parallelogram x y
  rw [hs, hd, discriminant_degree hc z hz, scalar_degree] at hsum
  have h : (x.degree : ℤ) + y.degree = 2 * (a^2 - a + c) := by linarith only [hsum]
  change (x.degree : ℤ) = _
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination (x.degree : ℤ) * h - hprod

#print axioms quadratic_degree
end PrimeTwists.Elliptic
