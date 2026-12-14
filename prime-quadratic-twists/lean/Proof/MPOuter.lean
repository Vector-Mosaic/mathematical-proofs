import MPCharacter
import MPWeights
import LMBase
import MBasic

/-! Removing squares from the Jacobi modulus in the outer Dirichlet series. -/

noncomputable section

namespace PrimeTwists.Moment

open DirichletCharacter
open scoped Classical

variable {q M k r : ℕ} {w : ℂ} (χ : DirichletCharacter ℂ q)

/-- The Euler factors omitted when one also requires coprimality with r. -/
def trim (r : ℕ) (w : ℂ) : ℂ :=
  ∏ p ∈ r.primeFactors, (1 - χ p * (p:ℂ)^(-w))

@[fun_prop]
theorem differentiable_trim (r : ℕ) : Differentiable ℂ (trim χ r) := by
  apply Differentiable.fun_finsetProd
  intro p hp
  have hn : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiable_const _).sub ((differentiable_const _).mul
    (differentiable_id.neg.const_cpow (.inl hn)))

theorem analyticAt_trim (r : ℕ) (w : ℂ) : AnalyticAt ℂ (trim χ r) w :=
  (differentiable_trim χ r).analyticAt w

theorem norm_trim_le (hr : 0 < r) {n : ℕ} (hw : -(n:ℝ) ≤ w.re) :
    ‖trim χ r w‖ ≤ (r:ℝ)^(n+1) := by
  rw [trim, norm_prod]
  calc
    _ ≤ ∏ p ∈ r.primeFactors, (p:ℝ)^(n+1) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p h
      have hp := Nat.prime_of_mem_primeFactors h
      have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
      have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
      have hpow : 1 ≤ (p:ℝ)^n := one_le_pow₀ h1
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      calc
        _ ≤ 1 + (p:ℝ)^(-w.re) :=
          add_le_add_right (mul_le_of_le_one_left (by positivity) (χ.norm_le_one p)) _
        _ ≤ 1 + (p:ℝ)^(n:ℝ) := add_le_add_right
          (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) _
        _ ≤ (p:ℝ)^(n+1) := by rw [Real.rpow_natCast, pow_succ]; nlinarith
    _ ≤ _ := by
      rw [Finset.prod_pow, ← Nat.cast_prod]
      exact pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r))) _

private theorem trim_cancel_level {s : ℕ} (hs : s ∣ q) (hs' : s ≠ 0) (hr : r ≠ 0) (w : ℂ) :
    trim χ (s*r) w = trim χ r w := by
  rw [trim, trim, Nat.primeFactors_mul hs' hr]
  symm
  apply Finset.prod_subset Finset.subset_union_right
  intro p hp hpr
  have hps := (Finset.mem_union.mp hp).resolve_right hpr
  have hnp : ¬ IsUnit (p : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime, (Nat.prime_of_mem_primeFactors hps).coprime_iff_not_dvd]
    exact not_not.mpr ((Nat.dvd_of_mem_primeFactors hps).trans hs)
  rw [MulChar.map_nonunit _ hnp, zero_mul, sub_zero]

/-- A level change at the regularized function, valid also at one by continuity. -/
theorem regL_changeLevel [NeZero q] {m : ℕ} [NeZero m] (hm : q ∣ m) (w : ℂ) :
    regL (changeLevel hm χ) w = regL χ w * trim χ m w := by
  suffices he : regL (changeLevel hm χ) = fun z => regL χ z * trim χ m z from
    congrFun he w
  apply Continuous.ext_on (dense_compl_singleton (1 : ℂ)) (differentiable_regL _).continuous
    ((differentiable_regL χ).mul (differentiable_trim χ m)).continuous
  intro z hz
  change z ≠ 1 at hz
  rw [Pi.mul_apply, regL_of_ne_one _ hz, regL_of_ne_one _ hz, LFunction_changeLevel _ _ (.inr hz),
    trim, mul_assoc]

theorem regL_mul_trim [NeZero q] [NeZero r] (w : ℂ) :
    regL χ w * trim χ r w = regL (changeLevel (dvd_mul_right q r) χ) w := by
  rw [regL_changeLevel, trim_cancel_level _ (dvd_refl q) (NeZero.ne q) (NeZero.ne r)]

variable {M k r : ℕ} (ψ : DirichletCharacter ℂ M)

/-- The square part of the Jacobi modulus contributes exactly a coprimality condition.
This also handles primes that divide both k and r. -/
theorem outer_character (hs : Squarefree k) (hr : r ≠ 0) (d : ℕ) :
    (changeLevel (dvd_mul_right (M*k) r) (twistCharacter ψ k)) d =
      ψ d * (jacobiSym (d:ℤ) (k*r^2):ℂ) := by
  let : NeZero r := ⟨hr⟩
  rw [jacobiSym.mul_right' _ hs.ne_zero (pow_ne_zero 2 hr), jacobiSym.pow_right,
    Int.cast_mul, ← mul_assoc, ← twistCharacter_apply ψ hs]
  by_cases h : d.Coprime ((M*k)*r)
  · have hd : (d:ℤ).gcd r = 1 :=
      (Int.gcd_natCast_natCast d r).trans (Nat.coprime_mul_iff_right.mp h).2
    rw [changeLevel_natCast_of_coprime _ _ h, jacobiSym.sq_one hd, Int.cast_one, mul_one]
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
    rcases not_and_or.mp (mt Nat.coprime_mul_iff_right.mpr h) with h|h
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h), zero_mul]
    · have hn : jacobiSym (d:ℤ) r = 0 := by
        rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
        exact h
      simp [hn]

variable [NeZero M] [NeZero k]

theorem outer_sum (hs : Squarefree k) (hr : r ≠ 0) (hw : 1 < w.re) :
    (w-1) * (∑' d : ℕ, ψ d * (jacobiSym (d:ℤ) (k*r^2):ℂ) * (d:ℂ)^(-w)) =
      regL (twistCharacter ψ k) w * trim (twistCharacter ψ k) r w := by
  let : NeZero r := ⟨hr⟩
  have h1 : w ≠ 1 := by rintro rfl; norm_num at hw
  have h0 : w ≠ 0 := by rintro rfl; norm_num at hw
  rw [regL_mul_trim, regL_of_ne_one _ h1, LFunction_eq_LSeries _ hw, LSeries]
  congr 1
  apply tsum_congr
  intro d
  rw [LSeries.term_of_ne_zero' h0, outer_character ψ hs hr, Complex.cpow_neg, div_eq_mul_inv]

/-- Both sides use regularized functions, so the same identity holds at the pole. -/
theorem outer_primitive [NeZero ψ.conductor] (hr : r ≠ 0) (w : ℂ) :
    regL (twistCharacter ψ k) w * trim (twistCharacter ψ k) r w =
      regL (primitiveTwist ψ k) w * trim (primitiveTwist ψ k) (M*r) w := by
  let : NeZero r := ⟨hr⟩
  rw [regL_mul_trim, ← primitiveTwist_changeLevel, ← changeLevel_trans, regL_changeLevel,
    mul_comm M k, mul_assoc, trim_cancel_level _ (dvd_mul_left _ _) (NeZero.ne k)
      (mul_ne_zero (NeZero.ne M) hr)]

theorem outer_one (ho : Odd k) (hs : Squarefree k) (hc : M.Coprime k) (hr : r ≠ 0) :
    regL (twistCharacter ψ k) 1 * trim (twistCharacter ψ k) r 1 =
      if ψ = 1 ∧ k = 1 then totFactor (M*r) else 0 := by
  let : NeZero r := ⟨hr⟩
  rw [regL_mul_trim, regL_one]
  have hh : changeLevel (dvd_mul_right (M*k) r) (twistCharacter ψ k) = 1 ↔
      ψ = 1 ∧ k = 1 :=
    (changeLevel_eq_one_iff _).trans ((twistCharacter_eq_one_iff ψ ho hs hc).trans and_comm)
  split
  · next h => rw [ite_eq_left (hh.mp h), (hh.mp h).2, mul_one, totFactor]
  · next h => rw [ite_eq_right (mt hh.mpr h)]

end PrimeTwists.Moment
