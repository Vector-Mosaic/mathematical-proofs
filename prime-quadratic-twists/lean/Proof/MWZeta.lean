import MBasic

/-!
# Partial zeta in its half-plane of absolute convergence

The coefficients are those of the principal character. In particular the
zeros at integers sharing a prime with the modulus omit exactly those Euler
factors, without a finite-product correction to the height bounds.
-/

noncomputable section
namespace PrimeTwists.Moment
open DirichletCharacter Filter
open scoped Topology

private theorem principal (M n : ℕ) :
    (1 : DirichletCharacter ℂ M) n = if n.Coprime M then 1 else 0 := by
  split
  · next h => exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n M).mpr h)
  · next h => exact MulChar.map_nonunit _ ((ZMod.isUnit_iff_coprime n M).not.mpr h)

private theorem principal_term (M : ℕ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun m : ℕ => (1 : DirichletCharacter ℂ M) m) s n =
      if n.Coprime M ∧ n ≠ 0 then (n : ℂ)^(-s) else 0 := by
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  rw [LSeries.term_of_ne_zero hn, principal, Complex.cpow_neg]
  by_cases h : n.Coprime M
  · rw [ite_eq_left h, ite_eq_left ⟨h, hn⟩, one_div]
  · rw [ite_eq_right h, ite_eq_right (fun H => h H.1), zero_div]

theorem zetaAway_eq_LSeries (M : ℕ) (s : ℂ) :
    zetaAway M s = LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ M) n) s :=
  tsum_congr fun n => (principal_term M s n).symm

theorem hasSum_zetaAway (M : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => if n.Coprime M ∧ n ≠ 0 then (n : ℂ)^(-s) else 0) (zetaAway M s) := by
  rw [zetaAway_eq_LSeries]
  have h := ((1 : DirichletCharacter ℂ M).LSeriesSummable_of_one_lt_re hs).LSeriesHasSum
  exact HasSum.congr_fun h fun n => (principal_term M s n).symm

theorem analytic_zetaAway (M : ℕ) [NeZero M] {s : ℂ} (hs : 1 < s.re) :
    AnalyticAt ℂ (zetaAway M) s := by
  let χ := (1 : DirichletCharacter ℂ M)
  have he : LFunction χ =ᶠ[𝓝 s] zetaAway M := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    exact (χ.LFunction_eq_LSeries hz).trans (zetaAway_eq_LSeries M z).symm
  apply AnalyticAt.congr _ he
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
  exact χ.differentiableAt_LFunction z (.inl (fun h => by simp [h] at hz))

theorem zetaAway_two_ne_zero (M : ℕ) : zetaAway M 2 ≠ 0 := by
  rw [zetaAway_eq_LSeries]
  exact (1 : DirichletCharacter ℂ M).LSeries_ne_zero_of_one_lt_re (by norm_num)

theorem zetaAway_bound (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 2 ≤ s.re → ‖zetaAway M s‖ ≤ C := by
  have hsum := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).hasSum
  refine ⟨max 1 (∑' n : ℕ, 1 / (n : ℝ)^2), lt_of_lt_of_le one_pos (le_max_left ..), ?_⟩
  intro s hs
  apply le_trans _ (le_max_right _ _)
  apply (hasSum_zetaAway M (by linarith : 1 < s.re)).norm_le_of_bounded hsum
  intro n
  split
  · next h =>
      have hn := Nat.pos_of_ne_zero h.2
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re,
        Real.rpow_neg (by positivity), one_div, ← Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le hn1 (by simpa))
  · rw [norm_zero]
    positivity

theorem hasProd_zetaAway (M : ℕ) [NeZero M] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => if p.val ∣ M then 1 else (1-(p.val:ℂ)^(-s))⁻¹)
      (zetaAway M s) := by
  rw [zetaAway_eq_LSeries]
  apply ((1 : DirichletCharacter ℂ M).LSeries_eulerProduct_hasProd hs).congr_fun
  rintro ⟨p,hp⟩
  change (if p ∣ M then 1 else (1-(p:ℂ)^(-s))⁻¹) =
    (1 - (1 : DirichletCharacter ℂ M) p * (p:ℂ)^(-s))⁻¹
  rw [principal]
  by_cases h : p ∣ M
  · rw [ite_eq_left h, ite_eq_right (mt hp.coprime_iff_not_dvd.mp (not_not.mpr h)),
      zero_mul, sub_zero, inv_one]
  · rw [ite_eq_right h, ite_eq_left (hp.coprime_iff_not_dvd.mpr h), one_mul]

theorem zetaAway_real_pos (M : ℕ) {x : ℝ} (hx : 1 < x) :
    0 < (zetaAway M (x : ℂ)).re := by
  have h := Complex.hasSum_re (hasSum_zetaAway M (s := (x : ℂ)) hx)
  rw [← h.tsum_eq]
  refine h.summable.tsum_pos ?_ 1 ?_
  · intro n
    split
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity),
        Complex.ofReal_re]
      positivity
    · exact le_rfl
  · simp

#print axioms analytic_zetaAway
#print axioms zetaAway_two_ne_zero
#print axioms zetaAway_bound
#print axioms hasProd_zetaAway
#print axioms zetaAway_real_pos

end PrimeTwists.Moment
