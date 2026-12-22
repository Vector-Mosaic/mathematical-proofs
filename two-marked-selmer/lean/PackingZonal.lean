import PackingGram

/-! # The normalized kernel and its three-term recurrence -/

noncomputable section
namespace TwoMarked.Packing

open MvPolynomial Finset CodeRate
variable {n : ℕ}

private theorem degree_sum {ι : Type*} (s : Finset ι) (f : ι → Poly n) (k : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ k) : (∑ i ∈ s, f i).totalDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (totalDegree_add _ _).trans (max_le (hf _ (mem_insert_self _ _))
      (ih (fun j hj => hf j (mem_insert_of_mem hj))))

private theorem degree_const (p : Poly n) (c : ℝ) :
    (C c * p).totalDegree ≤ p.totalDegree := by
  exact (totalDegree_mul _ _).trans (by simp)

theorem degree_zonal (x : Point n) (k : ℕ) : (zonal x k).totalDegree ≤ k := by
  have hl : (lin x).totalDegree ≤ 1 :=
    degree_sum _ _ _ fun i _ => (degree_const _ _).trans (totalDegree_X i).le
  have hr : (rad n).totalDegree ≤ 2 :=
    degree_sum _ _ _ fun i _ => (totalDegree_pow _ _).trans (by simp)
  induction k using Nat.twoStepInduction with
  | zero => simp [zonal]
  | one => exact hl
  | more k h₀ h₁ =>
    rw [zonal]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_mul _ _).trans ((add_le_add hl h₁).trans (by omega))
    · exact (degree_const _ _).trans ((totalDegree_mul _ _).trans
        ((add_le_add hr h₀).trans (by omega)))

def scale (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => scale n k / a n k

theorem scale_pos (hn : 3 ≤ n) (k : ℕ) : 0 < scale n k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => exact div_pos ih (coeff_a_pos hn k)

private theorem scale_step (hn : 3 ≤ n) (k : ℕ) :
    a n k * scale n (k+1) = scale n k :=
  mul_div_cancel₀ _ (coeff_a_pos hn k).ne'

def normalized (x : Point n) (k : ℕ) := C (scale n k) * zonal x k

theorem degree_normalized (x : Point n) (k : ℕ) :
    (normalized x k).totalDegree ≤ k :=
  (degree_const _ _).trans (degree_zonal x k)

theorem normalized_step (hn : 3 ≤ n) (x y : Point n) (hy : dp y y = 1) (k : ℕ) :
    dp x y * eval y (normalized x k) =
      a n k * eval y (normalized x (k+1)) + b n k * eval y (normalized x (k-1)) := by
  cases k with
  | zero => simp [normalized, scale, coeff_a_zero hn, zonal, b, eval_lin]
  | succ k =>
    simp only [normalized, map_mul, eval_C, Nat.add_sub_cancel]
    rw [← mul_assoc (a _ _), scale_step hn, zonal, map_sub, map_mul, eval_lin,
      map_mul, map_mul, eval_C, eval_rad, hy, one_mul, corr]
    linear_combination (b n (k+1) * eval y (zonal x k)) * scale_step hn k

theorem normalized_diag (hn : 3 ≤ n) {x : Point n} (hx : dp x x = 1) (k : ℕ) :
    eval x (normalized x k) = 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [normalized, scale, zonal]
  | one => simp [normalized, scale, zonal, coeff_a_zero hn, eval_lin, hx]
  | more k h₀ h₁ =>
    have h := normalized_step hn x x hx (k+1)
    rw [hx, h₁, Nat.add_sub_cancel, h₀] at h
    apply mul_left_cancel₀ (coeff_a_pos hn (k+1)).ne'
    linarith only [h, coeff_sum hn (k+1)]

variable {ι : Type*} [Fintype ι]

theorem normalized_psd (hn : 3 ≤ n) (k : ℕ) (x : ι → Point n)
    (hx : ∀ i, dp (x i) (x i) = 1) :
    Matrix.PosSemidef (Matrix.of fun i j => eval (x j) (normalized (x i) k)) := by
  convert (zonal_psd hn k x hx).smul (scale_pos hn k).le using 1
  ext i j
  simp [normalized]

/-- Nonnegative finite mixtures of normalized kernels preserve positivity. -/
def mix (w : ℕ → ℝ) (k : ℕ) (x : Point n) : Poly n :=
  ∑ j ∈ range (k+1), C (w j) * normalized x j

theorem degree_mix (w : ℕ → ℝ) (k : ℕ) (x : Point n) : (mix w k x).totalDegree ≤ k := by
  apply degree_sum
  intro j hj
  exact (degree_const _ _).trans ((degree_normalized x j).trans
    (Nat.le_of_lt_succ (mem_range.mp hj)))

theorem mix_diag (hn : 3 ≤ n) (w : ℕ → ℝ) (k : ℕ) {x : Point n} (hx : dp x x = 1) :
    eval x (mix w k x) = ∑ j ∈ range (k+1), w j := by
  simp only [mix, map_sum, map_mul, eval_C, normalized_diag hn hx, mul_one]

theorem mix_psd (hn : 3 ≤ n) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (k : ℕ)
    (x : ι → Point n) (hx : ∀ i, dp (x i) (x i) = 1) :
    Matrix.PosSemidef (Matrix.of fun i j => eval (x j) (mix w k (x i))) := by
  convert Matrix.posSemidef_sum (range (k+1))
    (fun j _ => (normalized_psd hn j x hx).smul (hw j)) using 1
  ext i j
  simp [mix, Matrix.sum_apply]

end TwoMarked.Packing
