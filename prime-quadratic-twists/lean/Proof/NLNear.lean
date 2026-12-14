import MSecond
import MACoeff
import LMBound

/-!
# The regularized series in the near region

The bound on the modified coefficients with ε = 1/2 costs one power of
n = k r². The character level costs k⁴, and deleting primes above r
costs at most r³. Hence the two remaining powers are k⁻⁶ and r⁻¹⁷.
These give normal convergence uniformly in t throughout the near region.
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex Filter DirichletCharacter
open scoped Classical Topology Real

variable (E : ShortCurve) (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M)
  {z t : ℂ}

private theorem near_open (z : ℂ) : IsOpen (nearT z) := by
  have hw₁ : IsOpen {t : ℂ | -(1/8) < t.re} := isOpen_lt continuous_const continuous_re
  have hw₂ : IsOpen {t : ℂ | ‖t‖ < 201} := isOpen_lt continuous_norm continuous_const
  have hw₃ : IsOpen {t : ℂ | -2 < (1 + t - z).re} :=
    isOpen_lt continuous_const (by fun_prop)
  exact (hw₁.inter hw₂).inter hw₃

private def nearWeight (u : ℕ × ℕ) : ℝ :=
  (1 / (u.1 : ℝ) ^ 17) * (1 / (u.2 : ℝ) ^ 6)

private theorem nearWeight_summable : Summable nearWeight :=
  summable_mul_of_summable_norm (f := fun r : ℕ => 1 / (r : ℝ)^17)
    (g := fun k : ℕ => 1 / (k : ℝ)^6)
    (Real.summable_one_div_nat_pow.mpr (show 1 < 17 by decide)).norm
    (Real.summable_one_div_nat_pow.mpr (show 1 < 6 by decide)).norm

private theorem norm_power {n : ℕ} (hn : 0 < n) (hz : 10 < z.re) :
    ‖(n : ℂ) ^ (-(1 + z))‖ ≤ 1 / (n : ℝ) ^ 11 := by
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [norm_natCast_cpow_of_pos hn, neg_re, add_re, one_re, Real.rpow_neg (by positivity),
    one_div, ← Real.rpow_natCast]
  apply inv_anti₀ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num; linarith)

omit [NeZero M] in
private theorem near_product (r k : ℕ) (hr : 0 < r) (hk : 0 < k) (A B : ℝ) (z : ℂ) :
    A * ((k*r^2 : ℕ) : ℝ) * (1 / ((k*r^2 : ℕ) : ℝ)^11) *
      (B * ((M*k : ℕ) : ℝ)^4 * Real.exp (5 * (202 + ‖z‖)) * (r : ℝ)^3) =
      (A * B * (M : ℝ)^4 * Real.exp (5 * 202)) * Real.exp (5 * ‖z‖) * nearWeight (r, k) := by
  unfold nearWeight
  simp only [Nat.cast_mul, Nat.cast_pow, mul_add, Real.exp_add]
  field_simp

private theorem near_estimate :
    ∃ D : ℝ, 0 < D ∧ ∀ (ψ : DirichletCharacter ℂ M) (z : ℂ), 10 < z.re →
      ∀ (u : ℕ × ℕ) (t : ℂ), t ∈ nearT z →
        ‖tailTerm E M ψ u.1 u.2 z t‖ ≤ D * Real.exp (5 * ‖z‖) * nearWeight u := by
  obtain ⟨A, hA, ha⟩ := modified_bound E (show 0 < (1/2 : ℝ) by norm_num)
  obtain ⟨B, hB, hb⟩ := regL_bound_half_plane
  have hM := NeZero.pos M
  refine ⟨A * B * (M : ℝ)^4 * Real.exp (5 * 202), by positivity, ?_⟩
  rintro ψ z hz ⟨r, k⟩ t ht
  dsimp only [tailTerm]
  split
  · rename_i hk
    have hk' := Nat.pos_of_ne_zero hk.1.ne_zero
    have hr := Nat.pos_of_ne_zero hk.2.2
    have hn : 0 < k * r ^ 2 := by positivity
    have hm := ha t ht.1.1.le (k*r^2)
    rw [show (1/2 + 1/2 : ℝ) = 1 by norm_num, Real.rpow_one] at hm
    have hpow := norm_power hn hz
    have : NeZero k := ⟨hk'.ne'⟩
    let χ := twistCharacter ψ k
    have hχ := hb (M*k) χ (1 + t - z) ht.2.le
    have htr : ‖trim χ r (1+t-z)‖ ≤ (r : ℝ)^3 :=
      norm_trim_le χ hr (n := 2) (by simpa only [Nat.cast_ofNat] using ht.2.le)
    have hw : ‖1 + t - z‖ ≤ 202 + ‖z‖ := by
      refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]
      linarith [ht.1.2]
    rw [norm_mul, norm_mul, norm_mul, ← near_product M r k hr hk']
    refine mul_le_mul (mul_le_mul hm hpow (norm_nonneg _) (by positivity))
      (mul_le_mul (hχ.trans ?_) htr (norm_nonneg _) (by positivity)) (by positivity)
      (by positivity)
    gcongr
  · rw [norm_zero]
    unfold nearWeight
    positivity

/-- Absolute convergence in both indices, before nesting the sums. -/
theorem summable_tailTerm (hz : 10 < z.re) (_hz' : z.re ≤ 12) (ht : t ∈ nearT z) :
    Summable (fun p : ℕ × ℕ => tailTerm E M ψ p.1 p.2 z t) := by
  obtain ⟨D, _, hD⟩ := near_estimate E M
  exact Summable.of_norm_bounded (nearWeight_summable.mul_left (D * Real.exp (5 * ‖z‖)))
    (fun p => hD ψ z hz p t ht)

private theorem hol_tailTerm (r k : ℕ) (z : ℂ) :
    DifferentiableOn ℂ (tailTerm E M ψ r k z) (nearT z) := by
  intro t ht
  apply DifferentiableAt.differentiableWithinAt
  unfold tailTerm
  by_cases hk : Squarefree k ∧ (k*r).Coprime M ∧ r ≠ 0
  · simp only [dite_eq_left hk]
    have : NeZero k := ⟨hk.1.ne_zero⟩
    have hd : DifferentiableAt ℂ (fun t : ℂ => 1 + t - z) t := by fun_prop
    have hL := differentiable_regL (twistCharacter ψ k)
    have htr := differentiable_trim (twistCharacter ψ k) r
    exact ((analytic_modified E _ ht.1.1.le).differentiableAt.mul (differentiableAt_const _)).mul
      ((hL.mul htr).differentiableAt.comp t hd)
  · simp only [dite_eq_right hk]
    exact differentiableAt_const _

/-- In the near region the same majorant proves normal convergence and
controls the growth in the independent variable z. -/
theorem innerN_near :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : DirichletCharacter ℂ M) (z : ℂ), 10 < z.re → z.re ≤ 12 →
      AnalyticOnNhd ℂ (innerN E M ψ z) (nearT z) ∧
      ∀ t ∈ nearT z, ‖innerN E M ψ z t‖ ≤ C * Real.exp (C * ‖z‖) := by
  obtain ⟨D, hD, h⟩ := near_estimate E M
  let C := max 5 (D * ∑' p, nearWeight p)
  have h₅ : 5 ≤ C := le_max_left _ _
  have hC : 0 < C := by linarith
  refine ⟨C, hC, ?_⟩
  intro ξ z hz hz'
  let f : ℕ × ℕ → ℂ → ℂ := fun p => tailTerm E M ξ p.1 p.2 z
  have hs := nearWeight_summable.hasSum.mul_left (D * Real.exp (5 * ‖z‖))
  have ht (t) (ht : t ∈ nearT z) : HasSum (fun p => f p t) (innerN E M ξ z t) := by
    have hh := summable_tailTerm E M ξ hz hz' ht
    exact hh.hasSum_iff.mpr hh.tsum_prod
  constructor
  · have hd := Complex.differentiableOn_tsum_of_summable_norm (F := f) hs.summable
      (fun p => hol_tailTerm E M ξ p.1 p.2 z) (near_open z) (h ξ z hz)
    exact (hd.congr (fun t ht' => (ht t ht').tsum_eq.symm)).analyticOnNhd (near_open z)
  · intro t ht'
    refine ((ht t ht').norm_le_of_bounded hs (fun p => h ξ z hz p t ht')).trans ?_
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (show D * ∑' p, nearWeight p ≤ C from
      le_max_right _ _) (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h₅ (norm_nonneg _))) hC.le

#print axioms summable_tailTerm
#print axioms innerN_near

end PrimeTwists.Moment
