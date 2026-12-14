module

public import PrimeTwists.ScalarAverageReduction
public import PrimeTwists.Trace

@[expose] public section

/-!
# Scalar congruences by averaging over an involution

A determinant-minus-one involution C gives the integral identity
X + C X C = tr(X) I + tr(C X) C. After conjugating and averaging again,
the coefficient of C is multiplied by tr(C H C H⁻¹). A power of the
first average corrects this multiplier modulo 2^n. The determinant
of the resulting group element is computed exactly.
-/

namespace PrimeTwists.Kummer

open Matrix

namespace ScalarAverage

section MatrixIdentities

variable {R : Type*} [CommRing R]

/-- For two by two matrices the adjugate is linear in the entries. -/
private theorem add_adjugate (X : Matrix (Fin 2) (Fin 2) R) :
    X + X.adjugate = X.trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [adjugate_fin_two, trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

variable {C : Matrix (Fin 2) (Fin 2) R}

/-- No division by two is needed to compute the trace of C. -/
theorem trace_involution (hc : C * C = 1) (hd : C.det = -1) : C.trace = 0 := by
  have h := matrix_add_det_smul_rightInverse C C hc
  rw [hd, neg_one_smul, add_neg_cancel] at h
  simpa using congrArg (fun X : Matrix (Fin 2) (Fin 2) R => X 0 0) h.symm

/-- The sum of X and its conjugate by C is an integral combination of I and C. -/
theorem average_identity (hd : C.det = -1) (X : Matrix (Fin 2) (Fin 2) R) :
    X + C * X * C = X.trace • (1 : Matrix (Fin 2) (Fin 2) R) + (C * X).trace • C := by
  have h : (C * X).trace • C = C * X * C - X.adjugate := by
    calc
      _ = ((C * X).trace • (1 : Matrix (Fin 2) (Fin 2) R)) * C := by rw [Matrix.smul_mul, one_mul]
      _ = _ := by
        rw [← add_adjugate, add_mul, adjugate_mul_distrib, mul_assoc X.adjugate,
          adjugate_mul, hd, neg_one_smul, mul_neg, mul_one, sub_eq_add_neg]
  rw [h, ← add_adjugate]
  abel

/-- The entire nonscalar part has the factor tr(C H C K) + r.
Here K is the inverse of H. -/
theorem twice_averaged (hc : C * C = 1) (hd : C.det = -1)
    {H K : Matrix (Fin 2) (Fin 2) R} (hk : H * K = 1) (kh : K * H = 1)
    (X : Matrix (Fin 2) (Fin 2) R) (r : R) :
    let U := X + C * X * C
    let Y := H * U * K
    Y + C * Y * C + r • U =
      ((2 + r) * X.trace) • (1 : Matrix (Fin 2) (Fin 2) R) +
        (((C * H * C * K).trace + r) * (C * X).trace) • C := by
  intro U Y
  have hC := trace_involution hc hd
  have hY : Y = X.trace • (1 : Matrix (Fin 2) (Fin 2) R) + (C * X).trace • (H * C * K) := by
    dsimp only [Y, U]
    rw [average_identity hd, mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul,
      add_mul, Matrix.smul_mul, hk, Matrix.smul_mul]
  have ht : Y.trace = 2 * X.trace := by
    rw [hY, trace_add, trace_smul, trace_smul, trace_one, trace_mul_comm (H * C) K,
      ← mul_assoc K, kh, one_mul, hC]
    simp [mul_comm]
  have hct : (C * Y).trace = (C * H * C * K).trace * (C * X).trace := by
    rw [hY, mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul, trace_add,
      trace_smul, trace_smul, hC, ← mul_assoc C, ← mul_assoc C H]
    simp [mul_comm]
  rw [average_identity hd Y, ht, hct, show U = _ from average_identity hd X]
  simp only [smul_add, smul_smul, add_mul, add_smul]
  abel

end MatrixIdentities

variable {G : Type*} [Group G] {ρ : G →* Mat}

/-- The word whose leading term is X + C X C when c is an involution. -/
def pair (c g : G) := g * (c * g * c)

theorem Leading.pairing {n : ℕ} {g c : G} {X : Mat}
    (hg : Leading ρ n g X) (hc : c * c = 1) :
    Leading ρ n (pair c g) (X + ρ c * X * ρ c) := by
  have h := hg.mul (hg.conj c)
  rwa [inv_eq_of_mul_eq_one_right hc] at h

theorem det_pair (ρ : G →* Mat) (c g : G) (hd : (ρ c).det = -1) :
    (ρ (pair c g)).det = (ρ g).det ^ 2 := by
  simp only [pair, map_mul, det_mul, hd]
  ring

theorem det_conj (ρ : G →* Mat) (h g : G) :
    (ρ (h * g * h⁻¹)).det = (ρ g).det := by
  rw [map_mul, map_mul, det_mul, det_mul, mul_comm (ρ h).det, mul_assoc, ← det_mul,
    ← map_mul, mul_inv_cancel, map_one, det_one, mul_one]

end ScalarAverage

open ScalarAverage

/-- An element scalar to precision 2n, with determinant an explicit power
of the starting determinant. The input g need only be trivial to precision n. -/
theorem scalar_average {G : Type*} [Group G] (ρ : G →* Mat) (c h g : G)
    (hc : c * c = 1) (hd : (ρ c).det = -1) (n r : ℕ)
    (hg : redMat n (ρ g) = 1)
    (hr : PadicInt.toZModPow n ((ρ c * ρ h * ρ c * ρ h⁻¹).trace + (r : ℤ_[2])) = 0) :
    ∃ y : G, redMat n (ρ y) = 1 ∧ (ρ y).det = (ρ g).det ^ (4 + 2 * r) ∧
      ∃ s : ℤ_[2], redMat (2 * n) (ρ y) = redMat (2 * n) (s • (1 : Mat)) := by
  obtain ⟨X, hX⟩ := leading_of_red_one hg
  have hU := hX.pairing hc
  have hY := ((hU.conj h).pairing hc).mul (hU.pow r)
  refine ⟨pair c (h * pair c g * h⁻¹) * (pair c g) ^ r, hY.red_one, ?_, ?_⟩
  · rw [map_mul, det_mul, det_pair ρ _ _ hd, ScalarAverage.det_conj, det_pair ρ _ _ hd,
      map_pow, det_pow, det_pair ρ _ _ hd, ← pow_mul, ← pow_mul, ← pow_add]
  · have hC : ρ c * ρ c = 1 := by rw [← map_mul, hc, map_one]
    have hk : ρ h * ρ h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have kh : ρ h⁻¹ * ρ h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [twice_averaged hC hd hk kh X (r : ℤ_[2])] at hY
    exact hY.scalar (by rw [map_mul, hr, zero_mul])

#print axioms ScalarAverage.average_identity
#print axioms ScalarAverage.twice_averaged
#print axioms scalar_average

end PrimeTwists.Kummer
