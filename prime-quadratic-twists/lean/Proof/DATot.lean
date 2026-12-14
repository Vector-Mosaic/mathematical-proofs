import MBasic

/-!
# The elementary factors on the diagonal

The product over the primes dividing M is real and belongs to (0,1].
The empty product covers both M = 0 and M = 1.
-/

noncomputable section
namespace PrimeTwists.Moment

private theorem tot_real_value (M : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ totFactor M = (t : ℂ) := by
  have hpos (p : ℕ) (hp : p ∈ M.primeFactors) : 0 < 1 - 1 / (p : ℝ) := by
    have hp' : 1 < (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt
    rw [sub_pos, div_lt_iff₀ (by linarith), one_mul]
    exact hp'
  refine ⟨∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)), Finset.prod_pos hpos,
    ?_, ?_⟩
  · calc
      _ ≤ ∏ _p ∈ M.primeFactors, (1 : ℝ) := Finset.prod_le_prod₀
        (fun p hp => (hpos p hp).le) fun p _ => sub_le_self _ (by positivity)
      _ = _ := by simp
  · simp [totFactor, Complex.ofReal_prod]

theorem tot_bound (M : ℕ) : ‖totFactor M‖ ≤ 1 := by
  obtain ⟨t, ht, ht', he⟩ := tot_real_value M
  rwa [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]

theorem tot_pos (M : ℕ) : 0 < (totFactor M).re := by
  obtain ⟨t, ht, _, he⟩ := tot_real_value M
  rwa [he, Complex.ofReal_re]

theorem tot_real (M : ℕ) : (totFactor M).im = 0 := by
  obtain ⟨t, _, _, he⟩ := tot_real_value M
  rw [he, Complex.ofReal_im]

@[simp] theorem tot_zero : totFactor 0 = 1 := by simp [totFactor]

@[simp] theorem tot_one : totFactor 1 = 1 := by simp [totFactor]

theorem tot_mul {m n : ℕ} (hc : m.Coprime n) :
    totFactor (m*n) = totFactor m * totFactor n := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa [Nat.Coprime] using hc
    simp [hn]
  by_cases hn : n = 0
  · subst n
    have hm : m = 1 := by simpa [Nat.Coprime] using hc
    simp [hm]
  simp only [totFactor, Nat.primeFactors_mul hm hn, Finset.prod_union hc.disjoint_primeFactors]

theorem tot_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    totFactor (p^(k+1)) = 1 - 1/(p:ℂ) := by
  rw [totFactor, Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp, Finset.prod_singleton]

#print axioms tot_mul
#print axioms tot_prime_pow
#print axioms tot_bound
#print axioms tot_pos
#print axioms tot_real

end PrimeTwists.Moment
