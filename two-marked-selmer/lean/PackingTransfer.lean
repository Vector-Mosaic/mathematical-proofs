import FieldSelmerRank
import PackingGrowth
import PackingPrimitive

/-! # From short-equation rank to integral points in a cubic field

The rank input comes from descent and the finite set of bad primes. The
point-count input comes from height separation and spherical packing. The
transfer uses only the divisor estimate and an absolute discriminant bound. -/

noncomputable section
namespace TwoMarked.ClassBound

open Component Packing Finset

abbrev shortRank (A B : ℤ) := Module.finrank ℤ (short (A:ℚ) (B:ℚ)).toAffine.Point

/-- Exact finite input to the rank estimate, before any losses are absorbed. -/
def ShortRankBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 3 →
    ∀ (A B : ℤ), (¬∃ x : ℚ, x^3 + (A:ℚ)*x + B = 0) → (short A B).Δ ≠ 0 →
    ∀ (z : K), z^3 + (A:K)*z + B = 0 →
      2^(shortRank A B) ≤ 2^(3*(1+(2*(short A B).Δ.natAbs).primeFactors.card)) * h₂ K

/-- All instances of the integral point estimate required in the transfer. -/
def IntegralPointBound : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ) (A B : ℤ),
    1 ≤ H → |(A:ℝ)| ≤ H^4 → |(B:ℝ)| ≤ H^6 → (short A B).Δ ≠ 0 →
    ∀ (s : Finset (ℤ × ℤ)),
      (∀ z ∈ s, z.2^2=z.1^3+A*z.1+B ∧ |(z.1:ℝ)| ≤ H^2 ∧ |(z.2:ℝ)| ≤ H^3) →
      (s.card : ℝ) ≤ C * H^ε * ((2:ℝ)^shortRank A B)^(0.4015:ℝ)

lemma exceptional_growth {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ) (n : ℕ), 1 ≤ H → 0 < n → (n:ℝ) ≤ 992 * H^12 →
      (2:ℝ)^(3*(1+n.primeFactors.card)) ≤ C * H^ε := by
  obtain ⟨D,hD,h⟩ := divisor_growth 3 (show 0 < ε/12 by positivity)
  refine ⟨8 * D * 992^(ε/12), by positivity, ?_⟩
  intro H n hH hn hsize
  have hpos := zero_lt_one.trans_le hH
  have hp : (2:ℝ)^n.primeFactors.card ≤ n.divisors.card := by
    exact_mod_cast two_pow_card_le hn
  calc
    _ = 8 * ((2:ℝ)^n.primeFactors.card)^3 := by
      rw [mul_add, mul_one, pow_add, mul_comm 3 n.primeFactors.card, pow_mul]
      norm_num
    _ ≤ 8 * (n.divisors.card:ℝ)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hp _) (by norm_num)
    _ ≤ 8 * (D * (n:ℝ)^(ε/12)) := mul_le_mul_of_nonneg_left (h n hn) (by norm_num)
    _ ≤ 8 * (D * (992*H^12)^(ε/12)) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hpos.le _), ← Real.rpow_natCast_mul hpos.le,
        show (↑(12:ℕ):ℝ) * (ε/12) = ε by push_cast; ring]
      ring

/-- Uniform in every exponent α in [0,1], so one estimate handles full
spheres and caps alike. -/
theorem rank_growth (hr : ShortRankBound) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 3 → ∀ (H : ℝ) (A B : ℤ),
      1 ≤ H → |(A:ℝ)| ≤ H^4 → |(B:ℝ)| ≤ H^6 →
      (∃ z : K, z^3 + (A:K)*z + B = 0 ∧ Algebra.adjoin ℚ ({z}:Set K) = ⊤) →
      ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      ((2:ℝ)^shortRank A B)^α ≤ D * H^ε * (h₂ K:ℝ)^α := by
  obtain ⟨D,hD,hg⟩ := exceptional_growth hε
  refine ⟨D,hD,?_⟩
  intro K _ _ hd H A B hH ha hb hroot α hα hα₁
  obtain ⟨z,hz,hgen⟩ := hroot
  have hn := primitive_no_rat hd hz hgen
  have hΔ := short_disc_ne hn
  let n := 2 * (short A B).Δ.natAbs
  have hn' : 0 < n := Nat.mul_pos (by decide) (Int.natAbs_pos.mpr hΔ)
  have he : (2:ℝ)^shortRank A B ≤ (2:ℝ)^(3*(1+n.primeFactors.card)) * h₂ K := by
    exact_mod_cast hr K hd A B hn hΔ z hz
  refine (Real.rpow_le_rpow (by positivity) he hα).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) hα₁).trans
    (hg H n hH hn' (short_disc_size hH ha hb))

theorem points_of_rank (hr : ShortRankBound) (hi : IntegralPointBound) : PointsBound := by
  intro ε hε
  obtain ⟨C,hC,hi'⟩ := hi (half_pos hε)
  obtain ⟨D,hD,hg⟩ := rank_growth hr (half_pos hε)
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro K _ _ hd H A B hH ha hb hz s hs
  have hpos := zero_lt_one.trans_le hH
  have hr' := hg K hd H A B hH ha hb hz 0.4015 (by norm_num) (by norm_num)
  obtain ⟨z,he,hgen⟩ := hz
  have hΔ := short_disc_ne (primitive_no_rat hd he hgen)
  apply (hi' H A B hH ha hb hΔ s hs).trans
  apply (mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ C * H^(ε/2))).trans_eq
  rw [show H^ε = H^(ε/2) * H^(ε/2) by rw [← Real.rpow_add hpos]; congr 1; ring]
  ring

theorem short_rank_bound : ShortRankBound := by
  intro K _ _ hd A B hn hΔ z hz
  exact FieldSelmer.short_bound K hd A B hn hΔ z hz

theorem points_of_integral (hi : IntegralPointBound) : PointsBound :=
  points_of_rank short_rank_bound hi

#print axioms points_of_integral

#print axioms points_of_rank

end TwoMarked.ClassBound
