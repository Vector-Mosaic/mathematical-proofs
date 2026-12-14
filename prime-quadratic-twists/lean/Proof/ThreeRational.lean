import ThreeDescent

/-! Rational points on the twists at primes congruent to 3 modulo 8. -/

namespace PrimeTwists.Congruent

variable {p : ℕ}

/-- Clear the denominator of the Euclidean parameter before descending. -/
private theorem no_ratio (hp : p.Prime) (h3 : p % 8 = 3) {t y : ℚ} (ht : 1 < t)
    (he : (p : ℚ)*t*(t+1)*(t-1) = y^2) : False := by
  let m := t.num.natAbs
  let n := t.den
  have hn : 0 < n := t.den_pos
  have hq : t = (m : ℚ) / n := by
    unfold m n
    rw [Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr (by linarith))]
    exact (Rat.num_div_den t).symm
  have hlt : n < m := by
    rw [hq, lt_div_iff₀ (by positivity), one_mul] at ht
    exact_mod_cast ht
  apply Descent.no_area hp h3 m n hn hlt
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨y * (n : ℚ)^2, ?_⟩
  unfold Descent.area
  push_cast [Nat.cast_sub hlt.le]
  rw [show y * (n : ℚ)^2 * (y * (n : ℚ)^2) = y^2 * (n : ℚ)^4 by ring, ← he, hq]
  field_simp

/-- On both real components the only rational affine points have `y = 0`.
Take the parameter `x/p` on the positive branch and `-p/x` on the negative one. -/
theorem ordinate_zero_three (hp : p.Prime) (h3 : p % 8 = 3) {x y : ℚ}
    (he : y^2 = x^3 - (p : ℚ)^2*x) : y = 0 := by
  by_contra hy
  have hpq : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  have hpos : 0 < x * (x - p) * (x + p) := by
    nlinarith only [he, sq_pos_of_ne_zero hy]
  rcases lt_or_ge x 0 with hx | hx
  · have hx' : -(p : ℚ) < x := by
      by_contra! h
      exact (not_le.mpr hpos) (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg_of_nonpos_of_nonpos hx.le (by linarith)) (by linarith))
    refine no_ratio hp h3 (t := -(p : ℚ) / x) (y := (p : ℚ)*y/x^2)
      ((lt_div_iff_of_neg hx).mpr (by linarith)) ?_
    rw [div_pow, mul_pow, he]
    field_simp [hx.ne]
    ring
  · have hx' : (p : ℚ) < x := by
      by_contra! h
      exact (not_le.mpr hpos) (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr h)) (by linarith))
    refine no_ratio hp h3 (t := x / (p : ℚ)) (y := y/(p : ℚ))
      ((lt_div_iff₀ hpq).mpr (by simpa)) ?_
    rw [div_pow, he]
    field_simp
    ring

open WeierstrassCurve.Affine

/-- Every rational point is killed by two. -/
theorem two_torsion_three (hp : p.Prime) (h3 : p % 8 = 3)
    (P : (E.primeTwist p hp).model.toAffine.Point) : (2 : ℤ) • P = 0 := by
  rw [two_zsmul]
  cases P with
  | zero => exact zero_add _
  | some x y h =>
    have he := ((E.primeTwist p hp).nonsingular_iff x y).mp h
    have hy := ordinate_zero_three hp h3 (x := x) (y := y) (by
      simpa [ShortCurve.primeTwist, ShortCurve.twist, E, sub_eq_add_neg] using he)
    rw [Point.some_add_self_eq_zero_iff h, evalEval_polynomialY, hy]
    simp [ShortCurve.model, WeierstrassCurve.toAffine]

theorem rank_zero_three (hp : p.Prime) (h3 : p % 8 = 3) :
    (E.primeTwist p hp).rank = 0 := by
  apply rank_eq_zero_iff.mpr
  exact fun P => ⟨2, by norm_num, two_torsion_three hp h3 P⟩

theorem twist_sign (p : ℕ) (hp : p.Prime) : E.negPrimeTwist p hp = E.primeTwist p hp := by
  ext <;> simp [ShortCurve.negPrimeTwist, ShortCurve.primeTwist, ShortCurve.twist, E]

theorem neg_rank_zero_three (hp : p.Prime) (h3 : p % 8 = 3) :
    (E.negPrimeTwist p hp).rank = 0 := by
  rw [twist_sign, rank_zero_three hp h3]

#print axioms rank_zero_three
#print axioms neg_rank_zero_three

end PrimeTwists.Congruent
