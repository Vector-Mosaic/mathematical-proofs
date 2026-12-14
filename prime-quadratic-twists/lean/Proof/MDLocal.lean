import MDSquares

/-!
# Square-part Euler products

The local series at a prime outside the omitted set is geometric after
its constant term. An elementary identity makes the remaining numerator
invariant under z ↦ −z.
-/
noncomputable section
namespace PrimeTwists.Moment
open scoped Classical

variable (E : ShortCurve) (M b : ℕ) {p : ℕ} {z t : ℂ}

def shift (z t : ℂ) := 2+2*t-2*z

theorem shift_large (hz' : z.re ≤ 12) (ht : 70 < t.re) : 1 < (shift z t).re := by
  norm_num [shift, Complex.mul_re]
  linarith

theorem shift_small (hp : p.Prime) (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    ‖(p:ℂ)^(-(shift z t))‖ < 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
    (by linarith [shift_large hz' ht])

theorem rPart_one (z t : ℂ) : rPart E M b z t 1 = 1 := by
  simp [rPart, radicalRatio]

theorem rPart_at_omitted (hp : p.Prime) (hm : p ∣ M) (z t : ℂ) :
    (∑' j : ℕ, rPart E M b z t (p^j)) = 1 := by
  have h0 (j : ℕ) (hj : j ≠ 0) : rPart E M b z t (p^j) = 0 := by
    refine ite_eq_right (fun h => ?_)
    exact hp.coprime_iff_not_dvd.mp (h.1.of_dvd_left (dvd_pow_self p hj)) hm
  rw [tsum_eq_single 0 h0, pow_zero, rPart_one]

theorem rPart_at_good (hp : p.Prime) (hm : ¬ p ∣ M)
    (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    (∑' j : ℕ, rPart E M b z t (p^j)) =
      1 + ratio E b p z t * (p:ℂ)^(-(shift z t)) * (1 - (p:ℂ)^(-(shift z t)))⁻¹ := by
  have hq := shift_small hp hz' ht
  have he (j : ℕ) : rPart E M b z t (p^(j+1)) =
      ratio E b p z t * (p:ℂ)^(-(shift z t)) * ((p:ℂ)^(-(shift z t)))^j := by
    have hc := hp.coprime_iff_not_dvd.mpr hm
    rw [rPart, ite_eq_left ⟨hc.pow_left _, pow_ne_zero _ hp.ne_zero⟩, radicalRatio,
      Nat.primeFactors_prime_pow (Nat.succ_ne_zero j) hp, Finset.prod_singleton, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, pow_succ]
    unfold shift
    ring
  have hs : HasSum (fun j : ℕ => rPart E M b z t (p^(j+1))) _ :=
    ((hasSum_geometric_of_norm_lt_one hq).mul_left
      (ratio E b p z t * (p:ℂ)^(-(shift z t)))).congr_fun fun j => he j
  have hu : Summable (fun j : ℕ => rPart E M b z t (p^j)) :=
    (summable_nat_add_iff 1).mp hs.summable
  rw [hu.tsum_eq_zero_add, pow_zero, rPart_one, hs.tsum_eq]

theorem rPart_product (hz : 10 < z.re) (hz' : z.re ≤ 12) (ht : 70 < t.re) :
    HasProd (fun p : Nat.Primes => ∑' j : ℕ, rPart E M b z t (p.val^j))
      (∑' r, rPart E M b z t r) :=
  EulerProduct.eulerProduct_hasProd (rPart_one E M b z t) (rPart_mul E M b)
    (rPart_summable E M b hz hz' ht) (by simp [rPart])

theorem adjust_eq (hp : p.Prime) (ht : 70 < t.re) :
    (1 - adjust p t) * (p:ℂ)^(-(2+2*t)) = adjust p t := by
  have hnp : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hn := Complex.cpow_ne_zero_iff.mpr (Or.inl hnp : (p:ℂ) ≠ 0 ∨ (2+2*t) = 0)
  have h : 1 + (p:ℂ)^(2+2*t) ≠ 0 := by
    intro he
    have hl := congrArg norm (eq_neg_of_add_eq_zero_right he)
    rw [norm_neg, norm_one, Complex.norm_natCast_cpow_of_pos hp.pos] at hl
    exact (ne_of_gt (Real.one_lt_rpow (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
      (show 0 < (2+2*t).re by norm_num [Complex.mul_re]; linarith))) hl
  rw [adjust, Complex.cpow_neg]
  generalize (p:ℂ)^(2+2*t) = x at hn h ⊢
  field_simp
  ring

private theorem expand_shift (hp : p.Prime) (z t : ℂ) :
    (p:ℂ)^(-(shift z t)) = (p:ℂ)^(-(2+2*t)) * ((p:ℂ)^z)^2 := by
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ (by exact_mod_cast hp.ne_zero : (p:ℂ) ≠ 0)]
  unfold shift
  push_cast
  ring_nf

theorem local_symmetry (hp : p.Prime) (hn : ¬ p ∣ conductor E) (z : ℂ) (ht : 70 < t.re) :
    numerator E b p z t * (1-(p:ℂ)^(-(shift z t))) +
      twistDenom E b p z * (p:ℂ)^(-(shift z t)) =
      if p ∣ b then 1 else symFactor E b p z t := by
  have hnp : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hb : p ∣ b
  · have hj : jacobiSym (b:ℤ) p = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
      exact mt hp.coprime_iff_not_dvd.mp (not_not.mpr hb) ∘ Nat.Coprime.symm
    simp [twistDenom, denom, numerator, localX, hj, hb]
  have hj : (jacobiSym (b:ℤ) p : ℂ)^2 = 1 := by
    have hc : (b:ℤ).gcd p = 1 :=
      (Int.gcd_natCast_natCast b p).trans (hp.coprime_iff_not_dvd.mpr hb).symm
    exact_mod_cast jacobiSym.sq_one hc
  have hx : (p:ℂ)^(-(1+z)) = (p:ℂ)⁻¹ * (p:ℂ)^(-z) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hnp, neg_add]
  have hq : (p:ℂ)^(-(3+2*t)) = (p:ℂ)⁻¹ * (p:ℂ)^(-(2+2*t)) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hnp]
    ring_nf
  rw [ite_eq_right hb, numerator, twistDenom, denom, ite_eq_right hn, symFactor, localX,
    mul_pow (jacobiSym (b:ℤ) p : ℂ), hj, one_mul, hx, hq, expand_shift hp, Complex.cpow_neg _ z]
  have he := adjust_eq hp ht
  have hy : (p:ℂ)^z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hnp)
  generalize (p:ℂ)^z = y at hy ⊢
  generalize (p:ℂ)^(-(2+2*t)) = Q at he ⊢
  generalize adjust p t = B at he ⊢
  generalize coeffE E p = a at ⊢
  generalize (jacobiSym (b:ℤ) p : ℂ) = η at ⊢
  field_simp
  linear_combination -a * η * y^2 * he

end PrimeTwists.Moment
