import PackingFischer

/-! # Differential identities for linear and radial multipliers -/

noncomputable section
namespace TwoMarked.Packing
open MvPolynomial Finset
variable {n : ℕ} (x y : Point n) (p q : Poly n) (c : ℝ)

theorem diff_lin (i : Fin n) : pderiv i (lin x) = C (x i) := by
  simp only [lin, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add]
  rw [sum_eq_single i]
  · rw [pderiv_X_self, mul_one]
  · intro j _ h
    rw [pderiv_X_of_ne h, mul_zero]
  · simp

theorem diff_rad (i : Fin n) : pderiv i (rad n) = 2 * X i := by
  rw [rad, map_sum, sum_eq_single i]
  · simp
  · intro j _ h
    rw [pderiv_pow, pderiv_X_of_ne h, mul_zero]
  · simp

theorem eval_lin : eval y (lin x) = dp x y := by
  simp [lin, dp]

theorem eval_rad : eval y (rad n) = dp y y := by
  simp [rad, dp, sq]

theorem along_sub : along x (p - q) = along x p - along x q := by
  simp [along, mul_sub, sum_sub_distrib]

theorem along_C : along x (C c * p) = C c * along x p := by
  simp only [along, pderiv_mul, pderiv_C, zero_mul, zero_add, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem along_lin_mul :
    along x (lin y * p) = C (dp x y) * p + lin y * along x p := by
  simp only [along, pderiv_mul, diff_lin, dp, map_sum, map_mul,
    sum_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem along_rad :
    along x (rad n * p) = 2 * lin x * p + rad n * along x p := by
  simp only [along, pderiv_mul, diff_rad]
  rw [lin, mul_sum  _ _ 2, sum_mul, mul_sum _ _ (rad n), ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem along_lin_pow (k : ℕ) :
    along x (lin y ^ (k+1)) = C (((k : ℝ) + 1) * dp x y) * lin y ^ k := by
  simp only [along, pderiv_pow, Nat.add_sub_cancel, diff_lin, dp, map_mul, map_sum,
    Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem euler_sub : euler (p - q) = euler p - euler q := by
  simp [euler, mul_sub, sum_sub_distrib]

theorem euler_C : euler (C c * p) = C c * euler p := by
  simp only [euler, pderiv_mul, pderiv_C, zero_mul, zero_add, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem euler_lin_mul :
    euler (lin x * p) = lin x * p + lin x * euler p := by
  simp only [euler, pderiv_mul, diff_lin, mul_add, sum_add_distrib]
  congr 1
  · rw [lin, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem euler_rad :
    euler (rad n * p) = 2 * rad n * p + rad n * euler p := by
  simp only [euler, pderiv_mul, diff_rad, mul_add, sum_add_distrib]
  congr 1
  · rw [rad, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem lap_sub : lap (p - q) = lap p - lap q := by
  simp [lap, sum_sub_distrib]

theorem lap_C : lap (C c * p) = C c * lap p := by
  simp only [lap, pderiv_mul, pderiv_C, zero_mul, zero_add, mul_sum]

theorem lap_lin_mul : lap (lin x * p) = 2 * along x p + lin x * lap p := by
  simp only [lap, along, pderiv_mul, map_add, diff_lin, pderiv_C,
    zero_mul, zero_add, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem diff_two (i : Fin n) : pderiv i (2 : Poly n) = 0 := by
  rw [show (2 : Poly n) = 1+1 by ring, map_add, ← map_one (C : ℝ →+* Poly n), pderiv_C, add_zero]

theorem lap_rad :
    lap (rad n * p) = (2 * n : Poly n) * p + 4 * euler p + rad n * lap p := by
  have hc : (2 * n : Poly n) * p = ∑ _i : Fin n, (2 : Poly n) * p := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hc]
  simp only [lap, euler, pderiv_mul, map_add, diff_rad, pderiv_X_self, diff_two,
    zero_mul, zero_add, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem lap_lin_pow (k : ℕ) :
    lap (lin x ^ (k+2)) =
      C (((k : ℝ)+2) * (k+1) * dp x x) * lin x ^ k := by
  simp only [lap, pderiv_pow, show k+2-1 = k+1 by omega, Nat.add_sub_cancel, diff_lin, pderiv_mul, pderiv_C,
    Derivation.map_natCast, diff_two, zero_mul, zero_add, mul_zero, add_zero,
    dp, map_mul, map_sum, map_add, map_natCast, map_ofNat, map_one, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem lap_along : lap (along x p) = along x (lap p) := by
  simp only [lap, along, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [pderiv_comm i j, pderiv_comm i j]

end TwoMarked.Packing
