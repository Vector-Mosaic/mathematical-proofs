import PackingDiff
import CodeRateBasic

/-! # Harmonic homogeneous polynomials on the sphere

For unit x we build monic zonal polynomials in the variable Y. The directional
derivative along x is a multiple of the preceding polynomial. This makes the
Laplacian vanish, the only cancellation needed for positivity. -/

noncomputable section
namespace TwoMarked.Packing
open MvPolynomial Finset CodeRate

variable {n : ℕ}

/-- Directional derivative multiplier for degree k+1. -/
def mult (n k : ℕ) : ℝ := (k+1 : ℝ) * a n k

/-- Recurrence coefficient in degree k+2. -/
def corr (n k : ℕ) : ℝ := b n (k+1) * a n k

theorem coeff_a_pos (hn : 3 ≤ n) (k : ℕ) : 0 < a n k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold a
  exact div_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [Nat.cast_nonneg (α := ℝ) k])

theorem coeff_sum (hn : 3 ≤ n) (k : ℕ) : a n k + b n k = 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  unfold a b
  rw [← add_div, div_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  ring

theorem coeff_a_zero (hn : 3 ≤ n) : a n 0 = 1 := by
  simpa [b] using coeff_sum hn 0

theorem corr_relation (hn : 3 ≤ n) (k : ℕ) :
    (2 * n + 4 * k : ℝ) * corr n k = 2 * mult n k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have den : (n : ℝ) - 2 + 2 * ((k : ℝ) + 1) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold corr b mult
  rw [Nat.cast_succ]
  field_simp
  ring

private theorem mult_rel (hn : 3 ≤ n) (k : ℕ) :
    mult n k - 2 * corr n k = mult n (k+1) - 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have d₀ : (n : ℝ) - 2 + 2 * (k : ℝ) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have d₁ : (n : ℝ) - 2 + 2 * ((k : ℝ) + 1) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold mult corr a b
  rw [Nat.cast_succ]
  generalize hx : ((n:ℝ)-2+2*(k:ℝ)) = x at *
  generalize hy : ((n:ℝ)-2+2*((k:ℝ)+1)) = y at *
  field_simp [d₀, d₁]
  subst x y
  ring

private theorem mult_rel' (hn : 3 ≤ n) (k : ℕ) :
    corr n (k+1) * mult n k = (mult n (k+2) - 1) * corr n k := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have d₀ : (n : ℝ) - 2 + 2 * ((k : ℝ) + 1) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have d₁ : (n : ℝ) - 2 + 2 * ((k : ℝ) + 1 + 1) ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← mult_rel hn (k+1)]
  unfold mult corr
  rw [show b n (k+1) = ((k:ℝ)+1)/(n-2+2*((k:ℝ)+1)) by simp [b],
    show b n (k+1+1) = ((k:ℝ)+1+1)/(n-2+2*((k:ℝ)+1+1)) by simp [b], Nat.cast_succ]
  generalize hx : ((n:ℝ)-2+2*((k:ℝ)+1)) = x at *
  generalize hy : ((n:ℝ)-2+2*((k:ℝ)+1+1)) = y at *
  field_simp [d₀, d₁]
  subst x y
  ring

/-- The y-variable polynomial, monic in x⋅y modulo the radial quadratic. -/
def zonal (x : Point n) : ℕ → Poly n
  | 0 => 1
  | 1 => lin x
  | k+2 => lin x * zonal x (k+1) - C (corr n k) * (rad n * zonal x k)

theorem euler_zonal (x : Point n) (k : ℕ) :
    euler (zonal x k) = (k : Poly n) * zonal x k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [zonal, euler]
  | one =>
    simp only [zonal, Nat.cast_one, one_mul, euler, diff_lin]
    rw [lin]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  | more k h₀ h₁ =>
    rw [zonal, euler_sub, euler_lin_mul, euler_C, euler_rad, h₀, h₁, Nat.cast_succ,
      Nat.cast_add, Nat.cast_ofNat]
    ring

theorem along_zonal (hn : 3 ≤ n) {x : Point n} (hx : dp x x = 1) (k : ℕ) :
    along x (zonal x (k+1)) = C (mult n k) * zonal x k := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp only [zonal, along, diff_lin, mult, coeff_a_zero hn, Nat.cast_zero, zero_add,
      mul_one]
    rw [← hx, dp, map_sum]
    exact sum_congr rfl fun _ _ => (map_mul C _ _).symm
  | one =>
    have hrel := mult_rel hn 0
    have hm : mult n 0 = 1 := by simp [mult, coeff_a_zero hn]
    rw [hm] at hrel
    rw [show zonal x (1+1) = lin x * zonal x 1 - C (corr n 0) * (rad n * zonal x 0) from rfl, along_sub, along_lin_mul, hx, map_one, along_C, along_rad, zonal,
      zonal, show along x (1 : Poly n) = 0 by simp [along],
      show along x (lin x) = 1 by
        simp only [along, diff_lin]
        simpa only [dp, map_sum, map_mul, map_one] using congrArg (C : ℝ →+* Poly n) hx]
    have hcm : C (mult n 1) = (2 : Poly n) - 2 * C (corr n 0) := by
      rw [show mult n 1 = 2 - 2*corr n 0 by linarith, map_sub, map_mul, map_ofNat]
    rw [hcm]
    ring
  | more k h₀ h₁ =>
    rw [zonal, along_sub, along_lin_mul, hx, map_one, along_C, along_rad, h₀, h₁]
    have cm := congrArg (C : ℝ →+* Poly n) (mult_rel hn (k+1))
    have cm' := congrArg (C : ℝ →+* Poly n) (mult_rel' hn k)
    simp only [map_sub, map_mul, map_one, map_ofNat] at cm cm'
    rw [show zonal x (k+2) = lin x * zonal x (k+1) - C (corr n k) * (rad n * zonal x k) from rfl]
    linear_combination
      lin x * zonal x (k+1) * cm - rad n * zonal x k * cm'

theorem lap_zonal (hn : 3 ≤ n) {x : Point n} (hx : dp x x = 1) (k : ℕ) :
    lap (zonal x k) = 0 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [zonal, lap]
  | one => simp [zonal, lap, diff_lin]
  | more k h₀ h₁ =>
    rw [zonal, lap_sub, lap_lin_mul, along_zonal hn hx, lap_C, lap_rad, h₀, h₁,
      euler_zonal]
    have hc := congrArg (C : ℝ →+* Poly n) (corr_relation hn k)
    simp only [map_mul, map_add, map_natCast, map_ofNat] at hc
    linear_combination -zonal x k * hc

end TwoMarked.Packing
