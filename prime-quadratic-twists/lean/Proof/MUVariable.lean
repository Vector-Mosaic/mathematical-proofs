import MTVariable
import MRReindex

/-!
# A square factor in the modified coefficient

For a squarefree k, set g = gcd(k,r) and k = g l. Then l is coprime to r,
so A_{k r²} splits into A_{g r²} A_l. The remaining test function of l
keeps its original period R whenever r divides R. On the entire strip,
the power of g absorbs the factor g in the linear bound for A_{g r²}.
-/

noncomputable section
namespace PrimeTwists.Moment

namespace Adjusted

private theorem linear_bound (E : ShortCurve) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℂ, -(1/8) ≤ t.re → ∀ n : ℕ,
      ‖modified E t n‖ ≤ A * (n : ℝ) := by
  obtain ⟨A, hA, h⟩ := modified_bound E (ε := 1/2) (by norm_num)
  refine ⟨A, hA, fun t ht n => ?_⟩
  simpa only [show (1/2 + 1/2 : ℝ) = 1 by norm_num, Real.rpow_one] using h t ht n

/-- Absolute convergence before the gcd reindexing, for any bounded weight. -/
theorem summable (E : ShortCurve) (r : ℕ) {D : ℝ} (hD : 0 < D)
    {h : ℕ → ℂ} (hh : ∀ k, ‖h k‖ ≤ D) {t : ℂ} (ht : 2 < t.re) :
    Summable (fun k : ℕ => if Squarefree k then
      modified E t (k*r^2) * h k * (k : ℂ)^(-(3/2+t)) else 0) := by
  obtain ⟨A, hA, h⟩ := linear_bound E
  have hs := (Real.summable_nat_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)).mul_left
    (A * (r : ℝ)^2 * D)
  apply hs.of_norm_bounded
  intro k
  split
  next hk =>
    have hk' : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
    have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk'
    have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast hk'
    have he : (-(3/2+t) : ℂ).re ≤ -3 := by norm_num; linarith
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hk']
    calc
      _ ≤ A * ↑(k*r^2) * D * (k : ℝ)^(-3 : ℝ) :=
        mul_le_mul (mul_le_mul (h t (by linarith) _) (hh k) (norm_nonneg _) (by positivity))
          (Real.rpow_le_rpow_of_exponent_le hk₁ he) (by positivity) (by positivity)
      _ = _ := by
        rw [show (-2 : ℝ) = 1 + -3 by norm_num, Real.rpow_add hk₀, Real.rpow_one]
        push_cast
        ring
  next =>
    rw [norm_zero]
    positivity

variable {U : Set ℂ} {R r : ℕ} {D : ℝ} {h : ℂ → ℕ → ℂ}

private def restrict (h : ℂ → ℕ → ℂ) (r g : ℕ) (t : ℂ) (l : ℕ) :=
  if l.Coprime r then h t (g*l) else 0

private theorem restrict_periodic (hrR : r ∣ R) {t : ℂ}
    (hp : Function.Periodic (h t) R) (g : ℕ) :
    Function.Periodic (restrict h r g t) R := by
  intro l
  have hc : (l + R).Coprime r ↔ l.Coprime r := by
    obtain ⟨m, rfl⟩ := hrR
    exact Nat.coprime_add_mul_left_left _ _ _
  simp only [restrict, hc, show h t (g*(l+R)) = h t (g*l) from PeriodicSF.dilate hp g l]

private theorem restrict_analytic
    (ha : ∀ k, AnalyticOnNhd ℂ (fun t => h t k) U) (r g l : ℕ) :
    AnalyticOnNhd ℂ (fun t => restrict h r g t l) U := by
  by_cases hc : l.Coprime r
  · simpa only [restrict, ite_eq_left hc] using ha (g*l)
  · simp only [restrict, ite_eq_right hc]
    exact analyticOnNhd_const

private theorem restrict_bound (hD : 0 < D) (hh : ∀ t ∈ U, ∀ k, ‖h t k‖ ≤ D)
    (r g : ℕ) : ∀ t ∈ U, ∀ l, ‖restrict h r g t l‖ ≤ D := by
  intro t ht l
  unfold restrict
  split
  · exact hh t ht _
  · simpa using hD.le

private def factor (E : ShortCurve) (r g : ℕ) (t : ℂ) :=
  modified E t (g*r^2) * (g : ℂ)^(-(3/2+t))

private theorem factor_analytic (E : ShortCurve) (r : ℕ) {g : ℕ} (hg : 0 < g)
    {t : ℂ} (ht : -(1/8) ≤ t.re) : AnalyticAt ℂ (factor E r g) t := by
  refine (analytic_modified E _ ht).mul (AnalyticAt.cpow analyticAt_const ?_ ?_)
  · fun_prop
  · exact Complex.mem_slitPlane_iff.mpr (.inl (by simpa using hg))

private theorem factor_bound {E : ShortCurve} {A : ℝ} (hA : 0 < A)
    {t : ℂ} (ht : -(1/8) ≤ t.re) (hb : ∀ n : ℕ, ‖modified E t n‖ ≤ A * (n : ℝ))
    (r : ℕ) {g : ℕ} (hg : 0 < g) : ‖factor E r g t‖ ≤ A * (r : ℝ)^2 := by
  have hg₀ : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hg₁ : 1 ≤ (g : ℝ) := by exact_mod_cast hg
  have he : (-(3/2+t) : ℂ).re ≤ -1 := by norm_num; linarith
  rw [factor, norm_mul, Complex.norm_natCast_cpow_of_pos hg]
  calc
    _ ≤ A * ↑(g*r^2) * (g : ℝ)^(-1 : ℝ) := mul_le_mul (hb _)
      (Real.rpow_le_rpow_of_exponent_le hg₁ he) (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_neg_one]; push_cast; field_simp

/-- Each inner sum is again a squarefree series with the same period. -/
private theorem factor_series (E : ShortCurve) (h : ℂ → ℕ → ℂ)
    {g : ℕ} (hg : g ∣ r) (t : ℂ) :
    (∑' l : ℕ, if Squarefree l ∧ l.Coprime r then
      modified E t (g*l*r^2) * h t (g*l) * ((↑(g*l) : ℂ)^(-(3/2+t))) else 0) =
    factor E r g t * ∑' l : ℕ, if Squarefree l then
      modified E t l * restrict h r g t l * (l : ℂ)^(-(3/2+t)) else 0 := by
  rw [← tsum_mul_left]
  refine tsum_congr fun l => ?_
  by_cases hl : Squarefree l
  · by_cases hc : l.Coprime r
    · have hd : l.Coprime (g*r^2) := (hc.of_dvd_right hg).mul_right (hc.pow_right 2)
      have he : (↑(g*l) : ℂ)^(-(3/2+t)) =
          (g : ℂ)^(-(3/2+t)) * (l : ℂ)^(-(3/2+t)) := by
        simpa using Complex.mul_cpow_ofReal_nonneg
          (Nat.cast_nonneg g) (Nat.cast_nonneg l) (-(3/2+t))
      rw [ite_eq_left ⟨hl, hc⟩, ite_eq_left hl, restrict, ite_eq_left hc, factor, he]
      rw [mul_right_comm g l, modified_mul E t hd.symm]
      ring
    · simp [hc, restrict]
  · simp [hl]

end Adjusted

open Adjusted

variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ}

/-- Removing the common primes costs at most r terms. Each contributes
at most a factor r² in addition to the bound for the squarefree series. -/
theorem adjusted_L_variable_cube (hmod : ModularInput N w) (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set ℂ, IsOpen U →
      U ⊆ {t | -1/8 < t.re ∧ ‖t‖ < 201} →
      ∀ R : ℕ, 0 < R → ∀ r : ℕ, 0 < r → r ∣ R →
      ∀ D : ℝ, 0 < D → ∀ h : ℂ → ℕ → ℂ,
      (∀ k, AnalyticOnNhd ℂ (fun t => h t k) U) →
      (∀ t ∈ U, Function.Periodic (h t) R) → (∀ t ∈ U, ∀ k, ‖h t k‖ ≤ D) →
      ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L U ∧
      (∀ t ∈ U, 2 < t.re → L t = ∑' k : ℕ, if Squarefree k then
        modified E t (k*r^2) * h t k * (k : ℂ)^(-(3/2+t)) else 0) ∧
      (∀ t ∈ U, ‖L t‖ ≤ C * (R : ℝ) * D * (r : ℝ)^3) := by
  obtain ⟨A, hA, hb⟩ := linear_bound E
  obtain ⟨C, hC, hper⟩ := squarefree_L_variable hmod E
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  intro U ho hU R hR r hr hrR D hD h ha hp hh
  choose L hLa hLe hLb using fun g : ℕ =>
    hper U ho hU R hR D hD (restrict h r g) (restrict_analytic ha r g)
      (fun t ht => restrict_periodic hrR (hp t ht) g) (restrict_bound hD hh r g)
  let term (g : ℕ) (t : ℂ) := if Squarefree g then factor E r g t * L g t else 0
  have hhalf (t : ℂ) (ht : t ∈ U) : -(1/8) ≤ t.re := by linarith [(hU ht).1]
  refine ⟨fun t => ∑ g ∈ r.divisors, term g t, ?_, ?_, ?_⟩
  · apply Finset.analyticOnNhd_fun_sum (f := term)
    intro g hg
    by_cases hs : Squarefree g
    · simp only [term, ite_eq_left hs]
      exact fun t ht => (factor_analytic E r (Nat.pos_of_mem_divisors hg)
        (hhalf t ht)).mul (hLa g t ht)
    · simp only [term, ite_eq_right hs]
      exact analyticOnNhd_const
  · intro t ht ht'
    rw [sum_squarefree_coprime (f := fun k =>
      modified E t (k*r^2) * h t k * (k : ℂ)^(-(3/2+t)))
      hr (Adjusted.summable E r hD (hh t ht) ht')]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [factor_series E h (Nat.mem_divisors.mp hg).1 t, ← hLe g t ht ht']
  · intro t ht
    have hn (g : ℕ) (hg : g ∈ r.divisors) :
        ‖term g t‖ ≤ A * (r : ℝ)^2 * (C * (R : ℝ) * D) := by
      unfold term
      split
      · rw [norm_mul]
        exact mul_le_mul (factor_bound hA (hhalf t ht) (hb t (hhalf t ht)) r
          (Nat.pos_of_mem_divisors hg)) (hLb g t ht) (norm_nonneg _) (by positivity)
      · rw [norm_zero]
        positivity
    calc
      _ ≤ ∑ g ∈ r.divisors, ‖term g t‖ := norm_sum_le _ _
      _ ≤ ∑ _g ∈ r.divisors, A * (r : ℝ)^2 * (C * (R : ℝ) * D) :=
        Finset.sum_le_sum hn
      _ = (r.divisors.card : ℝ) * (A * (r : ℝ)^2 * (C * (R : ℝ) * D)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (r : ℝ) * (A * (r : ℝ)^2 * (C * (R : ℝ) * D)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self r)
          (by positivity)
      _ = _ := by ring

/-- The coarser exponent used for the uniform majorant on the far side. -/
theorem adjusted_L_variable (hmod : ModularInput N w) (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set ℂ, IsOpen U →
      U ⊆ {t | -1/8 < t.re ∧ ‖t‖ < 201} →
      ∀ R : ℕ, 0 < R → ∀ r : ℕ, 0 < r → r ∣ R →
      ∀ D : ℝ, 0 < D → ∀ h : ℂ → ℕ → ℂ,
      (∀ k, AnalyticOnNhd ℂ (fun t => h t k) U) →
      (∀ t ∈ U, Function.Periodic (h t) R) → (∀ t ∈ U, ∀ k, ‖h t k‖ ≤ D) →
      ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L U ∧
      (∀ t ∈ U, 2 < t.re → L t = ∑' k : ℕ, if Squarefree k then
        modified E t (k*r^2) * h t k * (k : ℂ)^(-(3/2+t)) else 0) ∧
      (∀ t ∈ U, ‖L t‖ ≤ C * (R : ℝ) * D * (r : ℝ)^5) := by
  obtain ⟨C, hC, hper⟩ := adjusted_L_variable_cube hmod E
  refine ⟨C, hC, ?_⟩
  intro U ho hU R hR r hr hrR D hD h ha hp hh
  obtain ⟨L, hLa, hLe, hLb⟩ := hper U ho hU R hR r hr hrR D hD h ha hp hh
  refine ⟨L, hLa, hLe, fun t ht => (hLb t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hr)
    (by decide : 3 ≤ 5)) (by positivity)

#print axioms Adjusted.summable
#print axioms adjusted_L_variable_cube
#print axioms adjusted_L_variable

end PrimeTwists.Moment
