import MSecond

/-!
At t = z every regularized Dirichlet function is evaluated at one.
The only surviving character is principal and the only surviving
squarefree part is one. No convergence hypothesis is needed for this evaluation.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

variable (E : ShortCurve) {M : ℕ} [NeZero M]

theorem moment_nat_mul_cpow (a b : ℕ) (s : ℂ) :
    ((a*b : ℕ):ℂ)^s = (a:ℂ)^s * (b:ℂ)^s := by
  simpa only [Nat.cast_mul, Complex.ofReal_natCast] using
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b) s

theorem moment_sq_cpow (r : ℕ) (z : ℂ) :
    ((r^2 : ℕ):ℂ)^(-(1+z)) = (r:ℂ)^(-(2+2*z)) := by
  rw [pow_two, moment_nat_mul_cpow, ← pow_two, ← Complex.cpow_nat_mul]
  congr 1
  push_cast
  ring

private theorem tail_vanish (h8 : 8 ∣ M) (ψ : DirichletCharacter ℂ M)
    (r k : ℕ) (z : ℂ) (hne : ψ ≠ 1 ∨ k ≠ 1) : tailTerm E M ψ r k z z = 0 := by
  rw [tailTerm]
  split
  · next hk =>
      have hc := (Nat.coprime_mul_iff_left.mp hk.2.1).1
      have ho := Nat.coprime_two_right.mp (hc.of_dvd_right ((by decide : 2 ∣ 8).trans h8))
      let : NeZero k := ⟨hk.1.ne_zero⟩
      have hn : ¬ (ψ = 1 ∧ k = 1) := not_and_or.mpr hne
      dsimp only
      rw [add_sub_cancel_right, outer_one ψ ho hk.1 hc.symm hk.2.2, ite_eq_right hn, mul_zero]
  · rfl

private theorem tail_principal (r : ℕ) (z : ℂ) :
    tailTerm E M 1 r 1 z z = if r.Coprime M ∧ r ≠ 0 then
      modified E z (r^2) * (r:ℂ)^(-(2+2*z)) * totFactor (M*r) else 0 := by
  rw [tailTerm]
  by_cases hr : r.Coprime M ∧ r ≠ 0
  · have hs : Squarefree 1 ∧ (1*r).Coprime M ∧ r ≠ 0 := by simpa using hr
    rw [dite_eq_left hs, ite_eq_left hr, add_sub_cancel_right]
    dsimp only
    rw [outer_one 1 odd_one hs.1 (Nat.coprime_one_right M) hr.2,
      ite_eq_left ⟨rfl,rfl⟩, one_mul, moment_sq_cpow]
  · simp [hr]

theorem second_diagonal (M : ℕ) [NeZero M] (h8 : 8 ∣ M) (z : ℂ) :
    secondSide E M z z = diagonal E M z := by
  rw [secondSide, Finset.sum_eq_single (1 : DirichletCharacter ℂ M)]
  · rw [ite_eq_left (one_pow 2), one_mul, secondFactor, diagonal,
      ← two_mul z, show 2+2*z+2*z = 2+4*z by ring]
    congr 1
    rw [innerN, diagonalSum]
    apply tsum_congr
    intro r
    rw [tsum_eq_single 1 (fun k hk => tail_vanish E h8 1 r k z (.inr hk)), tail_principal]
  · intro ψ _ hψ
    have h : innerN E M ψ z z = 0 := by
      rw [innerN]
      simp_rw [fun r k => tail_vanish E h8 ψ r k z (.inl hψ), tsum_zero]
    rw [h, mul_zero]
  · simp

end PrimeTwists.Moment
