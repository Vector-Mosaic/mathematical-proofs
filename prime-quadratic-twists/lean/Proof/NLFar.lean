import GQPhase
import MUVariable
import MVSwap

/-!
# Continuation of the reflected series in the far region

Write s = 1+t-z. The periodic extension costs r¹³ and the adjusted series
costs the period 8 M r ℓ times r³. On the line Re z = 12 the reflected
power of r is r⁻²⁶. The power of ℓ has modulus at most ℓ⁻⁵ᐟ² because
Re s < -3/2. Thus the outer series has a summable majorant r⁻⁹ ℓ⁻³ᐟ².
-/

noncomputable section
namespace PrimeTwists.Moment
open Complex
open scoped Classical

variable {M r l : ℕ} {z t : ℂ}

private theorem far_open (z : ℂ) : IsOpen (farT z) := by
  have hw₁ : IsOpen {t : ℂ | -(1/8) < t.re} := isOpen_lt continuous_const continuous_re
  have hw₂ : IsOpen {t : ℂ | ‖t‖ < 201} := isOpen_lt continuous_norm continuous_const
  have hw₃ : IsOpen {t : ℂ | (1+t-z).re < -3/2} :=
    isOpen_lt (by fun_prop) continuous_const
  exact (hw₁.inter hw₂).inter hw₃

private def farWeight (p : ℕ × ℕ) : ℝ :=
  (1 / (p.1 : ℝ)^9) * (p.2 : ℝ)^(-(3/2) : ℝ)

private theorem farWeight_summable : Summable farWeight :=
  summable_mul_of_summable_norm (f := fun r : ℕ => 1 / (r : ℝ)^9)
    (g := fun l : ℕ => (l : ℝ)^(-(3/2) : ℝ))
    (Real.summable_one_div_nat_pow.mpr (show 1 < 9 by decide)).norm
    (Real.summable_nat_rpow.mpr (show (-(3/2) : ℝ) < -1 by norm_num)).norm

private def farPower (q r l : ℕ) (z t : ℂ) : ℂ :=
  (q : ℂ)^(1/2-(1+t-z)) * (r : ℂ)^(-(2+2*z)) * (l : ℂ)^((1+t-z)-1)

private theorem farPower_analytic {q : ℕ} (hq : 0 < q) (hl : 0 < l) (r : ℕ) (z : ℂ) :
    AnalyticOnNhd ℂ (farPower q r l z) (farT z) := by
  have ha : Differentiable ℂ (fun t : ℂ => 1/2-(1+t-z)) := by fun_prop
  have hb : Differentiable ℂ (fun t : ℂ => (1+t-z)-1) := by fun_prop
  have hh : Differentiable ℂ (farPower q r l z) :=
    ((ha.const_cpow (.inl (Nat.cast_ne_zero.mpr hq.ne'))).mul
      (differentiable_const ((r : ℂ)^(-(2+2*z))))).mul
      (hb.const_cpow (.inl (Nat.cast_ne_zero.mpr hl.ne')))
  exact hh.differentiableOn.analyticOnNhd (far_open z)

private theorem farPower_bound {q : ℕ} (hq : 0 < q) (hqM : q ≤ M) (hr : 0 < r) (hl : 0 < l)
    (hz : z.re = 12) (ht : t ∈ farT z) :
    ‖farPower q r l z t‖ ≤
      (M : ℝ)^12 * (1 / (r : ℝ)^26) * ((l : ℝ)^(-(3/2):ℝ) / l) := by
  have hq' : ‖(q : ℂ)^(1/2-(1+t-z))‖ ≤ (M : ℝ)^12 := by
    rw [norm_natCast_cpow_of_pos hq]
    refine (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq)
      (show (1/2-(1+t-z)).re ≤ (12 : ℕ) by norm_num; linarith [ht.1.1])).trans ?_
    rw [Real.rpow_natCast]
    gcongr
  have hr' : ‖(r : ℂ)^(-(2+2*z))‖ = 1 / (r : ℝ)^26 := by
    rw [norm_natCast_cpow_of_pos hr, neg_re, Real.rpow_neg (by positivity), one_div,
      show (2+2*z).re = (26 : ℕ) by norm_num; linarith, Real.rpow_natCast]
  have hl' : ‖(l : ℂ)^((1+t-z)-1)‖ ≤ (l : ℝ)^(-(3/2):ℝ) / l := by
    rw [norm_natCast_cpow_of_pos hl, sub_re, one_re, show (l : ℝ)^(-(3/2):ℝ) / l =
      (l : ℝ)^(-(3/2)-1:ℝ) by rw [Real.rpow_sub (by positivity), Real.rpow_one]]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hl)
      (by linarith [ht.2])
  rw [farPower, norm_mul, norm_mul, hr']
  exact mul_le_mul (mul_le_mul_of_nonneg_right hq' (by positivity)) hl'
    (norm_nonneg _) (by positivity)

private theorem far_product {q : ℕ} (hq : 0 < q) (hqM : q ≤ M) (hr : 0 < r) (hl : 0 < l)
    (hz : z.re = 12) (ht : t ∈ farT z) {A B : ℝ} {v : ℂ}
    (hv : ‖v‖ ≤ B * ((8*M*r*l : ℕ) : ℝ) * (A * Real.exp (A * ‖z‖) * (r : ℝ)^13) *
      (r : ℝ)^3) :
    ‖farPower q r l z t * v‖ ≤
      (8 * A * B * (M : ℝ)^13) * Real.exp (A * ‖z‖) * farWeight (r,l) := by
  rw [norm_mul]
  refine (mul_le_mul (farPower_bound hq hqM hr hl hz ht) hv (norm_nonneg _)
    (by positivity)).trans (le_of_eq ?_)
  simp only [farWeight, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

variable {w : ShortCurve → ℤˣ} (hmod : ModularInput conductor w)
  (E : ShortCurve) (M : ℕ) [NeZero M]

include hmod

/-- Use the single periodic extension in both the continued squarefree
series and the interchange identity for every positive dual index. -/
private theorem far_terms (h8 : 8 ∣ M) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (ψ : DirichletCharacter ℂ M) (z : ℂ), z.re = 12 → ∀ r : ℕ,
        ∃ F : ℕ → ℂ → ℂ, (∀ l, AnalyticOnNhd ℂ (F l) (farT z)) ∧
          (∀ l, ∀ t ∈ farT z, ‖F l t‖ ≤ B * Real.exp (A * ‖z‖) * farWeight (r,l)) ∧
          ∀ t ∈ farT z, t ∈ nearT z → (∑' l, F l t) = ∑' k, tailTerm E M ψ r k z t := by
  obtain ⟨A, hA, hphase⟩ := phase_exists M h8
  obtain ⟨B, hB, hseries⟩ := adjusted_L_variable_cube hmod E
  have hM := NeZero.pos M
  refine ⟨A, 8 * A * B * (M : ℝ)^13, hA, by positivity, ?_⟩
  intro ψ z hz r
  let : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  have hq := NeZero.pos ψ.conductor
  have hqM := Nat.le_of_dvd hM ψ.conductor_dvd_level
  rcases r.eq_zero_or_pos with rfl | hr
  · refine ⟨fun _ _ => 0, fun _ _ _ => analyticAt_const, ?_, ?_⟩
    · intro l t _
      rw [norm_zero]
      unfold farWeight
      positivity
    · intro t _ _
      simp [tailTerm]
  let D := A * Real.exp (A * ‖z‖) * (r : ℝ)^13
  have hD : 0 < D := by unfold D; positivity
  have hterm (l : ℕ) : ∃ (F : ℂ → ℂ) (h : ℂ → ℕ → ℂ),
      AnalyticOnNhd ℂ F (farT z) ∧
      (∀ t ∈ farT z, ‖F t‖ ≤
        (8 * A * B * (M : ℝ)^13) * Real.exp (A * ‖z‖) * farWeight (r,l)) ∧
      (∀ t ∈ farT z, 0 < l → ∀ k, ‖h t k‖ ≤ D) ∧
      (∀ t ∈ farT z, 0 < l → ∀ (k : ℕ) [NeZero k], Squarefree k →
        h t k = if (k*r).Coprime M then phase ψ k r l (1+t-z) else 0) ∧
      ∀ t ∈ farT z, t ∈ nearT z → F t = if l = 0 then 0 else
        farPower ψ.conductor r l z t * ∑' k : ℕ, if Squarefree k then
          modified E t (k*r^2) * h t k * (k : ℂ)^(-(3/2+t)) else 0 := by
    rcases l.eq_zero_or_pos with rfl | hl
    · refine ⟨fun _ => 0, fun _ _ => 0, fun _ _ => analyticAt_const, ?_,
        fun _ _ hl => (lt_irrefl _ hl).elim, fun _ _ hl => (lt_irrefl _ hl).elim,
        fun _ _ _ => by simp⟩
      intro t _
      rw [norm_zero]
      unfold farWeight
      positivity
    obtain ⟨h, ha, hp, hb, he⟩ := hphase ψ z hz r l hr hl
    have hd : r ∣ 8*M*r*l := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    obtain ⟨L, hLa, hLe, hLb⟩ := hseries (farT z) (far_open z) (fun _ ht => ⟨by linarith [ht.1.1], ht.1.2⟩)
      (8*M*r*l) (by positivity) r hr hd D hD h ha hp hb
    refine ⟨fun t => farPower ψ.conductor r l z t * L t, h,
      fun t ht => (farPower_analytic hq hl r z t ht).mul (hLa t ht),
      fun t ht => far_product hq hqM hr hl hz ht (hLb t ht),
      fun t ht _ => hb t ht, fun t ht _ k _ hk => he k hk t ht, ?_⟩
    intro t ht hn
    have ht' : 2 < t.re := by
      have hn' := hn.2
      rw [sub_re, add_re, one_re] at hn'
      linarith
    simp only [ite_eq_right hl.ne', hLe t ht ht']
  choose F h ha hb hbd he hF using hterm
  refine ⟨F, ha, hb, ?_⟩
  intro t ht hn
  rw [far_swap E ψ h8 hr hz ht hn (h := fun l => h l t) hD
    (fun l => hbd l t ht) (fun l => he l t ht)]
  exact tsum_congr fun l => hF l t ht hn

/-- Analytic continuation of the inner sum on the far side, agreeing
with its original definition throughout the intersection of the regions. -/
theorem innerN_far (h8 : 8 ∣ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ψ : DirichletCharacter ℂ M) (z : ℂ), z.re = 12 →
      ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (farT z) ∧
        (∀ t ∈ farT z, ‖L t‖ ≤ C * Real.exp (C * ‖z‖)) ∧
        ∀ t ∈ farT z, t ∈ nearT z → L t = innerN E M ψ z t := by
  obtain ⟨A, B, hA, _, h⟩ := far_terms hmod E M h8
  let C := max A (B * ∑' p, farWeight p)
  have hAC : A ≤ C := le_max_left _ _
  have hC : 0 < C := hA.trans_le hAC
  refine ⟨C, hC, ?_⟩
  intro ψ z hz
  choose F ha hb he using h ψ z hz
  let f : ℕ × ℕ → ℂ → ℂ := fun p => F p.1 p.2
  have hs := farWeight_summable.hasSum.mul_left (B * Real.exp (A * ‖z‖))
  have hbound (p : ℕ × ℕ) (t : ℂ) (ht : t ∈ farT z) :
      ‖f p t‖ ≤ B * Real.exp (A * ‖z‖) * farWeight p := hb p.1 p.2 t ht
  have hf (t : ℂ) (ht : t ∈ farT z) : Summable (fun p => f p t) :=
    Summable.of_norm_bounded hs.summable (fun p => hbound p t ht)
  refine ⟨fun t => ∑' p, f p t, ?_, ?_, ?_⟩
  · exact (Complex.differentiableOn_tsum_of_summable_norm (F := f) hs.summable
      (fun p => (ha p.1 p.2).differentiableOn) (far_open z) hbound).analyticOnNhd (far_open z)
  · intro t ht
    refine ((hf t ht).hasSum.norm_le_of_bounded hs (fun p => hbound p t ht)).trans ?_
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right (show B * ∑' p, farWeight p ≤ C from
      le_max_right _ _) (Real.exp_pos _).le).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hAC (norm_nonneg _))) hC.le
  · intro t ht hn
    exact (hf t ht).tsum_prod.trans (tsum_congr fun r => he r t ht hn)

#print axioms innerN_far

end PrimeTwists.Moment
