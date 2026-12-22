import PackingHarmonic

/-! # Positive zonal kernels

Fischer pairing kills the radial part against any harmonic polynomial. Pairing
against a pure linear power then gives ordinary point evaluation, up to an
explicit positive scalar. -/

noncomputable section
namespace TwoMarked.Packing

open MvPolynomial Finset
variable {n : ℕ}

/-- For a harmonic second argument, the monic zonal kernel may be replaced
by a pure power, because their difference is radial. -/
theorem fisch_harmonic (x : Point n) (k : ℕ) {p : Poly n} (hp : lap p = 0) :
    fisch k (zonal x k) p = fisch k (lin x ^ k) p := by
  induction k generalizing p with
  | zero => simp [zonal]
  | succ k ih =>
    cases k with
    | zero => simp [zonal]
    | succ k =>
      have h : lap (along x p) = 0 := by rw [lap_along, hp]; simp [along]
      rw [zonal, fisch_sub, fisch_C, fisch_rad, hp, fisch_zero, mul_zero, mul_zero,
        sub_zero, pow_succ', fisch_lin, fisch_lin, fisch_comm _ (along x p), ih h,
        fisch_comm _ (lin x ^ _)]

theorem fisch_eval (x y : Point n) (k : ℕ) :
    fisch k (zonal x k) (lin y ^ k) =
      (k.factorial : ℝ)^2 * eval y (zonal x k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [fisch, zonal]
  | one =>
    rw [zonal, pow_one, show lin x = lin x * 1 by rw [mul_one], ← pow_one (lin y),
      fisch_lin, along_lin_pow x y 0]
    simp [fisch, eval_lin]
  | more k h₀ h₁ =>
    rw [zonal, fisch_sub, fisch_lin, along_lin_pow, fisch_C, fisch_comm _ (lin y ^ _),
      h₁, fisch_C, fisch_rad, lap_lin_pow, fisch_C, fisch_comm _ (lin y ^ _), h₀]
    simp only [map_sub, map_mul, eval_lin, eval_C, eval_rad, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ]
    ring

theorem fisch_zonal (hn : 3 ≤ n) {x : Point n} (hx : dp x x = 1)
    (y : Point n) (k : ℕ) :
    fisch k (zonal x k) (zonal y k) =
      (k.factorial : ℝ)^2 * eval y (zonal x k) := by
  rw [fisch_comm, fisch_harmonic _ _ (lap_zonal hn hx k), fisch_comm, fisch_eval]

variable {ι : Type*} [Fintype ι]

theorem fisch_psd (k : ℕ) (p : ι → Poly n) :
    Matrix.PosSemidef (Matrix.of fun i j => fisch k (p i) (p j)) := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simpa using fisch_comm k (p j) (p i)
  intro w
  have h := fisch_nonneg k (∑ i, C (w i) * p i)
  rw [fisch_sum] at h
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial, Matrix.of_apply]
  convert h using 1
  apply sum_congr rfl
  intro i _
  rw [fisch_C, fisch_comm, fisch_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [fisch_C, fisch_comm, mul_comm]

theorem zonal_psd (hn : 3 ≤ n) (k : ℕ) (x : ι → Point n) (hx : ∀ i, dp (x i) (x i) = 1) :
    Matrix.PosSemidef (Matrix.of fun i j => eval (x j) (zonal (x i) k)) := by
  have h := fisch_psd k (fun i => zonal (x i) k)
  have hp : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  convert h.smul (show 0 ≤ ((k.factorial : ℝ)^2)⁻¹ by positivity) using 1
  ext i j
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, fisch_zonal hn (hx i)]
  rw [inv_mul_cancel_left₀ (by positivity)]

end TwoMarked.Packing
