import OrbitAction

/-! Multiplicative identities for the four linear substitutions. -/
open Matrix hiding J
noncomputable section
namespace TwoMarked.Orbit

variable {K : Type} [CommRing K]

theorem pair_mul (A B C D : Small K) :
    pair (A*B) (C*D) = pair A C * pair B D := by
  ext i j
  simp only [pair, of_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
  ring!

@[simp] theorem pair_one : pair (1 : Small K) 1 = 1 := by
  ext i j
  change (1 : Small K) (hi i) (hi j) * (1 : Small K) (lo i) (lo j) = (1 : Mat K) i j
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [hi,lo]

theorem transform_mul (g h : Fin 4 → Small K) (B : Mat K) :
    transform (g * h) B = transform g (transform h B) := by
  simp only [transform, Pi.mul_apply, pair_mul, transpose_mul, Matrix.mul_assoc]

@[simp] theorem transform_one (B : Mat K) : transform 1 B = B := by
  simp [transform]

theorem factor_mul (g h : Fin 4 → Small K) :
    factor (g * h) = factor g * factor h := by
  simp only [factor, Pi.mul_apply, det_mul]
  ring

@[simp] theorem factor_one : factor (1 : Fin 4 → Small K) = 1 := by
  simp [factor]

end TwoMarked.Orbit
