import MSetup
import MACoeff

/-!
# Absolute convergence before interchanging the Dirichlet variables

Expand the weight into its finite character sum. Each separate character
has norm at most one, so the same product of two convergent series bounds
all contributions. The modulus needs no lower bound for this estimate.
-/

noncomputable section

namespace PrimeTwists.Moment
open scoped Classical

variable (E : ShortCurve) (M : ℕ) [NeZero M] {z t : ℂ}

/-- Contribution of a single character before regularization. -/
def characterTerm (ψ : DirichletCharacter ℂ M) (z t : ℂ) (p : ℕ × ℕ) : ℂ :=
  if p.2.Coprime M ∧ p.2 ≠ 0 then
    (modified E t p.2 * (p.2 : ℂ)^(-(1+z))) *
    (ψ p.1 * (jacobiSym (p.1 : ℤ) p.2 : ℂ) * (p.1 : ℂ)^(-(1+t-z)))
  else 0

theorem raw_character_sum (z t : ℂ) (p : ℕ × ℕ) :
    rawTerm E M z t p.1 p.2 =
      ∑ ψ : DirichletCharacter ℂ M,
        (if ψ^2 = 1 then (1:ℂ) else 0) * characterTerm E M ψ z t p := by
  unfold rawTerm
  by_cases h : p.2.Coprime M ∧ p.2 ≠ 0
  · rw [ite_eq_left h, weight_eq_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [characterTerm, ite_eq_left h]
    ring
  · simp [h, characterTerm]

private theorem coefficient_summable (hz : 1 < z.re) (ht : -(1/8) ≤ t.re) :
    Summable fun n : ℕ => ‖modified E t n * (n:ℂ)^(-(1+z))‖ := by
  obtain ⟨C, hC, hc⟩ := modified_bound E (show (0:ℝ) < 1/2 by norm_num)
  have hs := (Real.summable_nat_rpow.mpr (show -z.re < -1 by linarith)).mul_left C
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hs
  intro n
  by_cases hn : n = 0
  · simp [hn]
    positivity
  have hp : (0 : ℝ) < n := by positivity
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  refine (mul_le_mul_of_nonneg_right (hc t ht n) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hp, Complex.neg_re, Complex.add_re, Complex.one_re]
  ring_nf

omit [NeZero M] in
theorem summable_characterTerm (ψ : DirichletCharacter ℂ M)
    (hz : 1 < z.re) (ht : -(1/8) ≤ t.re) (hw : 1 < (1+t-z).re) :
    Summable (characterTerm E M ψ z t) := by
  have hd : Summable fun d : ℕ => ‖(d:ℂ)^(-(1+t-z))‖ := by
    simpa only [Complex.cpow_neg, one_div] using
      (Complex.summable_one_div_nat_cpow.mpr hw).norm
  have hn := coefficient_summable E hz ht
  refine Summable.of_norm_bounded
    (hd.mul_of_nonneg hn (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) ?_
  rintro ⟨d,n⟩
  simp only [characterTerm]
  split
  · have hj : ‖(jacobiSym (d:ℤ) n : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy d n with he|he|he <;> simp [he]
    have hψ : ‖ψ d * (jacobiSym (d:ℤ) n : ℂ)‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one d)).trans hj
    rw [norm_mul, norm_mul (ψ d * _), mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hψ) (norm_nonneg _)
  · rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Absolute convergence of the original series on pairs of indices. -/
theorem summable_raw (_h8 : 8 ∣ M)
    (hz : 10 < z.re) (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    Summable (fun p : ℕ × ℕ => rawTerm E M z t p.1 p.2) := by
  have hw : 1 < (1+t-z).re := by simp; linarith
  simp_rw [raw_character_sum]
  exact summable_sum fun ψ _ =>
    (summable_characterTerm E M ψ (by linarith) (by linarith) hw).mul_left _

#print axioms summable_raw

end PrimeTwists.Moment
