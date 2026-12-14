import ECMassBase
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A square divisor of a four-dimensional determinant

All three-row minors vanish modulo p. Factoring p out of the adjugate
therefore makes the cube of the original determinant divisible by p⁴.
-/

namespace PrimeTwists.Elliptic.Mass
open Matrix

/-- A rank drop of at least two modulo a prime forces its square to divide the determinant. -/
theorem gram_dvd {p : ℕ} [Fact p.Prime] (A : Matrix (Fin 4) (Fin 4) ℤ)
    (h : (A.map (Int.castRingHom (ZMod p))).rank ≤ 2) : (p : ℤ)^2 ∣ A.det := by
  let f := Int.castRingHom (ZMod p)
  have hcof (i j : Fin 4) : (p : ℤ) ∣ A.adjugate i j := by
    have hz : ((A.map f).submatrix j.succAbove i.succAbove).det = 0 := by
      by_contra hn
      have hr := ((A.map f).rank_submatrix_le j.succAbove i.succAbove).trans h
      rw [rank_of_det_ne_zero hn, Fintype.card_fin] at hr
      exact (by decide : ¬ (3 ≤ 2)) hr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f.mapMatrix A.adjugate i j = 0
    rw [RingHom.map_adjugate, RingHom.mapMatrix_apply, adjugate_fin_succ_eq_det_submatrix,
      hz, mul_zero]
  choose B hB using hcof
  have he : A.adjugate = (p : ℤ) • Matrix.of B := by
    ext i j
    exact hB i j
  have hpow : (p : ℤ)^4 ∣ A.det^3 := by
    refine ⟨(Matrix.of B).det, ?_⟩
    have hd := congrArg Matrix.det he
    rw [det_adjugate, det_smul, Fintype.card_fin] at hd
    exact hd
  have hp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by
    simpa only [Int.natAbs_natCast] using (Fact.out : p.Prime))
  obtain ⟨a, ha⟩ := hp.dvd_of_dvd_pow ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans hpow)
  rw [ha, mul_pow, pow_succ (p : ℤ) 3] at hpow
  have hd := (mul_dvd_mul_iff_left (pow_ne_zero 3 hp.ne_zero)).mp hpow
  rw [ha, sq]
  exact mul_dvd_mul_left _ (hp.dvd_of_dvd_pow hd)

#print axioms gram_dvd
end PrimeTwists.Elliptic.Mass
