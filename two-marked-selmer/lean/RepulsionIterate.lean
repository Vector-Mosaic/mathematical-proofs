import RepulsionDup

/-! # Height bounds by iterating homogeneous duplication

The first j doublings take place in the large-abscissa region.
At the end of that stretch, the uniform error in all later height
comparisons is smaller than the height already gained. It suffices
to take 4^j comparable to the logarithm of the coefficient scale.
Thus only a logarithmic number of fine colours is required. -/

noncomputable section
open Filter Real
namespace TwoMarked.Repulsion

/-- The homogeneous iterates are deliberately not reduced. -/
structure Doubles (A B : ℝ) (x y : ℕ → ℝ) : Prop where
  xstep : ∀ n, x (n+1) = num A B (x n) (y n)
  ystep : ∀ n, y (n+1) = den A B (x n) (y n)

variable {A B S : ℝ} {x y : ℕ → ℝ}

lemma Doubles.pos (hdbl : Doubles A B x y) (hs : 1 ≤ S) (ha : |A| ≤ S^2)
    (hb : |B| ≤ S^3) (hd : 1 ≤ |disc A B|) (h : 0 < mass (x 0) (y 0)) (n : ℕ) :
    0 < mass (x n) (y n) := by
  have hs₀ : 0 ≤ S := by linarith
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [hdbl.xstep,hdbl.ystep]
    exact pos_of_mul_pos_right ((pow_pos ih 4).trans_le (global_step hs ha hb hd))
      (by positivity)

private lemma mass_weighted (u v : ℝ) (hs : 1 ≤ S) : mass u v ≤ mass u (S*v) := by
  unfold mass
  rw [abs_mul,abs_of_nonneg (show 0 ≤ S by linarith)]
  exact max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) hs)

/-- Upper bound allowing arbitrary common factors in the iterates. -/
theorem Doubles.upper (hdbl : Doubles A B x y) (hs : 1 ≤ S) (ha : |A| ≤ S^2)
    (hb : |B| ≤ S^3) (hd : 1 ≤ |disc A B|)
    (hx : |x 0| ≤ S) (hy : y 0 = 1) (n : ℕ) :
    log (mass (x n) (y n)) ≤ 4^n * (log S + 2*log 2) := by
  have hs₀ : 0 < S := by linarith
  have hm (m : ℕ) := hdbl.pos hs ha hb hd
    (show 0 < mass (x 0) (y 0) by simp [mass,hy]) m
  let M (m : ℕ) := mass (x m) (S*y m)
  have hp (m : ℕ) : 0 < M m := (hm m).trans_le (mass_weighted _ _ hs)
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h (m : ℕ) : log (M m) + 2*log 2 ≤ 4^m * (log S + 2*log 2) := by
    induction m with
    | zero =>
      have he : M 0 = S := by simp [M,mass,hy,abs_of_pos hs₀,max_eq_right hx]
      rw [he,pow_zero,one_mul]
    | succ m ih =>
      have he : M (m+1) ≤ 2^4 * (M m)^4 := by
        unfold M
        rw [hdbl.xstep,hdbl.ystep]
        exact (weighted_step hs ha hb).trans
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      have hu := log_le_log (hp _) he
      rw [log_mul (by norm_num) ((pow_pos (hp m) 4).ne'), log_pow, log_pow] at hu
      norm_num only [Nat.cast_ofNat] at hu
      rw [pow_succ]
      linarith
  exact (log_le_log (hm _) (mass_weighted _ _ hs)).trans (by linarith [h n])

/-- One step in the large-abscissa region. -/
private lemma early {u v t : ℝ} (hs : 1 ≤ S) (ha : |A| ≤ S^2) (hb : |B| ≤ S^3)
    (ht : 1 ≤ t) (h : (t*16)*S*|v| ≤ |u|) (hu : 0 < |u|) :
    t*S*|den A B u v| ≤ |num A B u v| ∧
    0 < |num A B u v| ∧ 4 * log |u| ≤ log |num A B u v| + log 2 := by
  have hs₀ : 0 ≤ S := by linarith
  have ht₀ : 0 ≤ t := by linarith
  have h' : 8*S*|v| ≤ |u| := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : 8 ≤ t*16) hs₀) (abs_nonneg _)).trans h
  obtain ⟨h₁,h₂⟩ := large_step hs ha hb h'
  have h₃ := pos_of_mul_pos_right ((pow_pos hu 4).trans_le h₁) (by norm_num)
  refine ⟨?_,h₃,?_⟩
  · calc
      _ ≤ t*S*(8 * |u|^3 * |v|) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = (t*16*S*|v|) * (|u|^3/2) := by ring
      _ ≤ |u| * (|u|^3/2) := mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ _ := by linarith
  · have hl := log_le_log (pow_pos hu 4) h₁
    rw [log_mul (by norm_num) h₃.ne', log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith

private lemma early_stretch {j : ℕ} (hdbl : Doubles A B x y) (hs : 1 ≤ S)
    (ha : |A| ≤ S^2) (hb : |B| ≤ S^3)
    (hx : 2^16*16^j*S*|y 0| ≤ |x 0|) (hy : 1 ≤ |y 0|) :
    4^j * (log S + 15*log 2) ≤ log (mass (x j) (y j)) := by
  have hs₀ : 0 < S := by linarith
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h (m : ℕ) (hₘ : m ≤ j) :
      2^16*16^(j-m)*S*|y m| ≤ |x m| ∧ 0 < |x m| ∧
      4^m * (log S + 15*log 2) + log 2 ≤ log |x m| := by
    induction m with
    | zero =>
      have h₀ : 2^16*S ≤ |x 0| := calc
        _ ≤ 2^16*16^j*S*|y 0| := by
          apply le_trans _ (le_mul_of_one_le_right (by positivity) hy)
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
            (one_le_pow₀ (by norm_num))) hs₀.le
        _ ≤ _ := hx
      have hl := log_le_log (by positivity) h₀
      rw [log_mul (by norm_num) hs₀.ne',log_pow] at hl
      norm_num only [Nat.cast_ofNat] at hl
      exact ⟨hx,lt_of_lt_of_le (by positivity) h₀, by rw [pow_zero]; linarith⟩
    | succ m ih =>
      obtain ⟨h₁,h₂',h₃⟩ := ih (by omega)
      rw [show j-m = (j-(m+1))+1 by omega,pow_succ (16:ℝ),← mul_assoc] at h₁
      obtain ⟨h₄,h₅,h₆⟩ := early hs ha hb
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) h₁ h₂'
      rw [hdbl.xstep,hdbl.ystep,pow_succ (4:ℝ)]
      exact ⟨h₄,h₅,by linarith⟩
  obtain ⟨_,hp,hl⟩ := h j le_rfl
  exact le_trans (by linarith : 4^j*(log S+15*log 2) ≤ log |x j|)
    (log_le_log hp (le_max_left _ _))

/-- Number of equally spaced bins per coarse unit. -/
def resolution (N : ℕ) := 4096*(N+1)

/-- Lower bound in the regime created by the real colouring. -/
theorem Doubles.lower {N : ℕ} (hdbl : Doubles A B x y)
    (hs : 1 ≤ S) (hsN : S ≤ ((2:ℝ)^N)^2)
    (ha : |A| ≤ S^2) (hb : |B| ≤ S^3) (hd : 1 ≤ |disc A B|)
    (hx : ((resolution N:ℝ)^2-2)*S*|y 0| ≤ |x 0|) (hy : 1 ≤ |y 0|) :
    ∀ᶠ n : ℕ in atTop, 4^n * (log S + 2*log 2) ≤ log (mass (x n) (y n)) := by
  have hs₀ : 0 < S := by linarith
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by simp : (1:ℝ) ≤ N+1) (by norm_num : (1:ℝ) < 4)
  let j := k+1
  have hj : (N:ℝ)+1 ≤ 4^j := hk'.le
  have hj' : (4:ℝ)^j ≤ 4*(N+1) := by unfold j; rw [pow_succ]; linarith
  have hl : (2:ℝ)^16*16^j ≤ (resolution N:ℝ)^2-2 := by
    rw [show (16:ℝ)^j = (4^j)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    unfold resolution
    push_cast
    nlinarith [pow_le_pow_left₀ (by positivity) hj' 2, Nat.cast_nonneg (α:=ℝ) N]
  have hinit := early_stretch hdbl hs ha hb (le_trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hs₀.le) (abs_nonneg _)) hx) hy
  have hm (n : ℕ) := hdbl.pos hs ha hb hd
    ((show 0 < |y 0| by linarith).trans_le (le_max_right _ _)) n
  have herr : log (2^22 * S^7) ≤ 36*((N:ℝ)+1)*log 2 := by
    have hs' := log_le_log hs₀ hsN
    rw [log_pow,log_pow] at hs'
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
    norm_num only [Nat.cast_ofNat] at hs' ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) h₂]
  have h (n : ℕ) (hn : j ≤ n) :
      4^n * (log S + 2*log 2) + 12*((N:ℝ)+1)*log 2 ≤ log (mass (x n) (y n)) := by
    induction n,hn using Nat.le_induction with
    | base =>
      linarith [mul_le_mul_of_nonneg_right hj h₂, mul_nonneg (show 0 ≤ (4:ℝ)^j by positivity) h₂]
    | succ n hn ih =>
      have hstep : mass (x n) (y n) ^ 4 ≤ 2^22*S^7 * mass (x (n+1)) (y (n+1)) := by
        rw [hdbl.xstep,hdbl.ystep]
        exact global_step hs ha hb hd
      have hl' := log_le_log (pow_pos (hm n) 4) hstep
      rw [log_pow,log_mul (by positivity) (hm _).ne'] at hl'
      norm_num only [Nat.cast_ofNat] at hl' herr
      rw [pow_succ]
      linarith
  filter_upwards [eventually_ge_atTop j] with n hn
  exact le_trans (le_add_of_nonneg_right (by positivity)) (h n hn)

end TwoMarked.Repulsion
