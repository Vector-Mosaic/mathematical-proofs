import LocalRecurrence
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

noncomputable section
namespace PrimeTwists.Moment

open Canonical WeierstrassCurve TwistCoefficients
open scoped WeierstrassCurve NumberField

/-- The quadratic form is multiplied by the norm of Frobenius at each step. -/
private theorem conserved (a p : ℝ) (u : ℕ → ℝ) (h₀ : u 0 = 1) (h₁ : u 1 = a)
    (hr : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - p * u k) (k : ℕ) :
    u (k + 1) ^ 2 - a * u (k + 1) * u k + p * u k ^ 2 = p ^ (k + 1) := by
  induction k with
  | zero => rw [h₀, h₁]; ring
  | succ k ih =>
    rw [hr k, pow_succ p (k+1), ← ih]
    ring

/-- Completing the square bounds the error after replacing the next term
by half the trace times the current term. This also covers a repeated root. -/
private theorem quadratic_bound (a p : ℝ) (hp : 0 ≤ p) (ha : a ^ 2 ≤ 4 * p)
    (u : ℕ → ℝ) (h₀ : u 0 = 1) (h₁ : u 1 = a)
    (hr : ∀ k : ℕ, u (k + 2) = a * u (k + 1) - p * u k) (k : ℕ) :
    |u k| ≤ ((k : ℝ) + 1) * (Real.sqrt p)^k := by
  have hs := Real.sq_sqrt hp
  have hin : |a / 2| ≤ Real.sqrt p :=
    abs_le_of_sq_le_sq (by linarith) (Real.sqrt_nonneg _)
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    have hdiff : |u (k+1) - a / 2 * u k| ≤ (Real.sqrt p)^(k+1) := by
      apply abs_le_of_sq_le_sq _ (by positivity)
      rw [← pow_mul, Nat.mul_comm, pow_mul, hs]
      have h := conserved a p u h₀ h₁ hr k
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (u k))]
    calc
      _ ≤ |u (k+1) - a / 2 * u k| + |a / 2 * u k| := by
        simpa only [sub_add_cancel] using abs_add_le (u (k+1) - a / 2 * u k) (a / 2 * u k)
      _ ≤ (Real.sqrt p)^(k+1) + Real.sqrt p * (((k : ℝ) + 1) * (Real.sqrt p)^k) := by
        rw [abs_mul]
        exact add_le_add hdiff (mul_le_mul hin ih (abs_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by push_cast; ring


attribute [local instance 2000] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

theorem trace_bound (E : ShortCurve) (p : ℕ) (hp : p.Prime) :
    (E.model.LFunction p : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
  have h := (primeReduction E p hp).frobeniusTrace_sq_le_four_mul_card
  rw [residue_card, primePlace_norm] at h
  rw [curve_prime E p hp]
  exact_mod_cast h

/-- The linear factor at a bad prime has trace in {0,1,-1}. -/
theorem singular_bound (E : ShortCurve) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ conductor E) : |(E.model.LFunction p : ℝ)| ≤ 1 := by
  have hbad := prime_dvd_conductor_iff_bad E (primePlace p hp)
  rw [primePlace_norm, ← reduction_Δ_eq_zero_iff] at hbad
  let W := primeReduction E p hp
  have hΔ : W.Δ = 0 := hbad.mp hd
  rw [curve_prime E p hp]
  change |(W.frobeniusTrace : ℝ)| ≤ 1
  by_cases hz : W.c₄ = 0
  · rw [W.frobeniusTrace_eq_zero_of_c₄_eq_zero hΔ hz]
    norm_num
  by_cases hs : W.nodePolynomial.Splits
  · rw [W.frobeniusTrace_eq_one_of_splits hΔ hz hs]
    norm_num
  rw [W.frobeniusTrace_eq_neg_one_of_not_splits hΔ hs]
  norm_num

private theorem linear_bound (a : ℝ) (ha : |a| ≤ 1) (u : ℕ → ℝ)
    (h₀ : u 0 = 1) (h₁ : u 1 = a) (hr : ∀ k : ℕ, u (k+2) = a * u (k+1))
    (k : ℕ) : |u k| ≤ 1 := by
  induction k with
  | zero => simp [h₀]
  | succ k ih =>
    cases k with
    | zero => simpa [h₁] using ha
    | succ k =>
      rw [hr k, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans ih

/-- The Hasse estimate for every prime power, also at singular fibres. -/
theorem prime_bound (E : ShortCurve) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ‖(E.model.LFunction (p^k) : ℂ)‖ ≤ ((k : ℝ)+1) * (Real.sqrt p)^k := by
  rw [Complex.norm_intCast]
  let u (k : ℕ) : ℝ := (E.model.LFunction (p^k) : ℝ)
  have h₀ : u 0 = 1 := by simp [u, E.model.isMultiplicative_LFunction.map_one]
  have h₁ : u 1 = (E.model.LFunction p : ℝ) := by simp [u]
  by_cases hd : p ∣ conductor E
  · have hr (l : ℕ) : u (l+2) = (E.model.LFunction p : ℝ) * u (l+1) := by
      simp only [u, curve_recurrence E p hp l, ite_eq_left hd, zero_mul, sub_zero, Int.cast_mul]
    have hs : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)
    exact (linear_bound _ (singular_bound E p hp hd) u h₀ h₁ hr k).trans
      (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hs))
  · apply quadratic_bound _ _ (by positivity) (trace_bound E p hp) u h₀ h₁ _ k
    intro l
    simp only [u, curve_recurrence E p hp l, ite_eq_right hd, Int.cast_mul, Int.cast_sub, Int.cast_natCast]

#print axioms prime_bound

private theorem coeff_mul (E : ShortCurve) {a b : ℕ} (hab : a.Coprime b) :
    ‖(E.model.LFunction (a * b) : ℂ)‖ =
      ‖(E.model.LFunction a : ℂ)‖ * ‖(E.model.LFunction b : ℂ)‖ := by
  rw [E.model.isMultiplicative_LFunction.map_mul_of_coprime hab, Int.cast_mul, norm_mul]

private theorem linear_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
  exact_mod_cast Nat.lt_two_pow_self (n := k)

/-- A bound without a curve-dependent constant, valid also at zero. -/
theorem coarse (E : ShortCurve) (n : ℕ) :
    ‖(E.model.LFunction n : ℂ)‖ ≤ (n : ℝ)^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hs : Real.sqrt p ≤ p := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity)]
      nlinarith
    rw [Nat.cast_pow, sq]
    exact (prime_bound E p hp k).trans
      (mul_le_mul ((linear_le_two_pow k).trans (pow_le_pow_left₀ (by norm_num) hp₂ k))
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs k) (by positivity) (by positivity))
  | coprime a b _ _ hab ha hb =>
    rw [coeff_mul E hab, Nat.cast_mul, mul_pow]
    exact mul_le_mul ha hb (norm_nonneg _) (by positivity)

#print axioms coarse

/-- The loss from the factor k+1 is at most a fixed factor per distinct
small prime. For a large prime even that factor is unnecessary. -/
private theorem absorb {ε C : ℝ} {N : ℕ} (hε : 0 < ε) (hN : 2 ≤ (N : ℝ)^ε)
    (hC : 1 ≤ C) (hc : 1 ≤ C * ((2 : ℝ)^ε - 1))
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k : ℝ) + 1 ≤ (if p < N then C else 1) * ((p : ℝ)^ε)^k := by
  by_cases h : p < N
  · rw [ite_eq_left h]
    have h₂ : (2 : ℝ)^ε ≤ (p : ℝ)^ε :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) hε.le
    have hu : 0 ≤ (2 : ℝ)^ε - 1 :=
      sub_nonneg.mpr (Real.one_lt_rpow (by norm_num) hε).le
    have hb := one_add_mul_le_pow (show -2 ≤ (2 : ℝ)^ε - 1 by linarith) k
    rw [add_sub_cancel] at hb
    calc
      _ ≤ C + (k : ℝ) * (C * ((2 : ℝ)^ε - 1)) := by
        rw [add_comm (k : ℝ)]
        exact add_le_add hC (le_mul_of_one_le_right (by positivity) hc)
      _ = C * (1 + (k : ℝ) * ((2 : ℝ)^ε - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hb.trans (pow_le_pow_left₀ (by positivity) h₂ k)) (by linarith)
  · rw [ite_eq_right h, one_mul]
    have h' : 2 ≤ (p : ℝ)^ε :=
      hN.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_of_not_gt h) hε.le)
    exact (linear_le_two_pow k).trans (pow_le_pow_left₀ (by norm_num) h' k)

private theorem weighted (E : ShortCurve) {ε C : ℝ} {N : ℕ} (hε : 0 < ε)
    (hN : 2 ≤ (N : ℝ)^ε) (hC : 1 ≤ C) (hc : 1 ≤ C * ((2 : ℝ)^ε - 1))
    (n : ℕ) : ‖(E.model.LFunction n : ℂ)‖ ≤
      C ^ (n.primeFactors.filter (· < N)).card * (n : ℝ) ^ (1/2 + ε : ℝ) := by
  have hCp : 0 < C := by linarith
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => rw [ArithmeticFunction.map_zero, Int.cast_zero, norm_zero]
            positivity
  | one => simp [E.model.isMultiplicative_LFunction.map_one]
  | prime_pow p k hp hk =>
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpow : ((p ^ k : ℕ) : ℝ) ^ (1/2 + ε : ℝ) =
        ((p : ℝ)^ε)^k * (Real.sqrt p)^k := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul hp₀.le, mul_comm,
        Real.rpow_mul_natCast hp₀.le, add_comm, Real.rpow_add hp₀, mul_pow, Real.sqrt_eq_rpow]
    have hfac : C ^ ((p^k).primeFactors.filter (· < N)).card =
        if p < N then C else 1 := by
      rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.filter_singleton]
      split <;> simp
    rw [hpow, hfac, ← mul_assoc]
    exact (prime_bound E p hp k).trans
      (mul_le_mul_of_nonneg_right (absorb hε hN hC hc hp k) (by positivity))
  | coprime a b ha hb hab ia ib =>
    have ha₀ : a ≠ 0 := by omega
    have hb₀ : b ≠ 0 := by omega
    rw [coeff_mul E hab, Nat.primeFactors_mul ha₀ hb₀, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      mul_mul_mul_comm]
    exact mul_le_mul ia ib (norm_nonneg _) (by positivity)

/-- The constant can be chosen simultaneously for every short curve over ℚ.
At most N prime factors are small, irrespective of multiplicity. -/
theorem uniform_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : ShortCurve) (n : ℕ),
      ‖(E.model.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ (1/2 + ε : ℝ) := by
  obtain ⟨N,hn⟩ := exists_nat_gt ((2 : ℝ) ^ ε⁻¹)
  have hN : 2 ≤ (N : ℝ)^ε := by
    have h := Real.rpow_le_rpow (by positivity) hn.le hε.le
    rwa [Real.rpow_inv_rpow (by norm_num) hε.ne'] at h
  let d := (2 : ℝ)^ε - 1
  have hd : 0 < d := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hε)
  let C := 1 + d⁻¹
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hc : 1 ≤ C * d := by
    unfold C
    rw [add_mul, one_mul, inv_mul_cancel₀ hd.ne']
    exact le_add_of_nonneg_left hd.le
  refine ⟨C^N, pow_pos (by linarith) _, fun E n => ?_⟩
  have hcount : (n.primeFactors.filter (· < N)).card ≤ N := by
    refine le_trans (Finset.card_le_card (t := Finset.range N) ?_) (Finset.card_range N).le
    intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  exact (weighted E hε hN hC hc n).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hcount) (by positivity))

theorem bound (E : ShortCurve) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      ‖(E.model.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ (1/2 + ε : ℝ) := by
  obtain ⟨C,hC,h⟩ := uniform_bound hε
  exact ⟨C,hC,h E⟩

#print axioms uniform_bound
#print axioms bound

end PrimeTwists.Moment
