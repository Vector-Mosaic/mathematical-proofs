import RepulsionUnion
import PackingSphere
import CodeRateNumbers

/-! # Uniform integral-point bounds for short Weierstrass equations

With coefficients of weights 4, 6 and coordinates of weights 2, 3,
the number of integral points costs H^ε times the indicated power of
two to the Mordell–Weil rank. Prescribing a cap reduces the power.
Both statements include every integral model, with no minimality
restriction. -/

noncomputable section
open scoped RealInnerProductSpace
namespace TwoMarked.Repulsion
open Component Packing

private lemma positive_exponent {c α : ℝ} (hc : 0 < c) (hc₁ : c < 1)
    (hr : CodeRate.rate c < α * Real.log 2) : 0 ≤ α := by
  have hv := CodeRate.threshold_pos hc hc₁
  have h₁ := Real.log_pos (by linarith : 1 < 1 + CodeRate.threshold c)
  have h₂ := Real.log_lt_log hv (show CodeRate.threshold c < 1 + CodeRate.threshold c by linarith)
  unfold CodeRate.rate CodeRate.entropy at hr
  exact (pos_of_mul_pos_left (by nlinarith [mul_lt_mul_of_pos_left h₂ hv] : 0 < α * Real.log 2)
    (Real.log_nonneg (by norm_num))).le

/-- Uniform count of integral points on the full sphere. -/
theorem integral_points_rate {ε α : ℝ} (hε : 0 < ε)
    (hr : CodeRate.rate (1/2) < α * Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ) (A B : ℤ),
    1 ≤ H → |(A:ℝ)| ≤ H^4 → |(B:ℝ)| ≤ H^6 → (short A B).Δ ≠ 0 →
    ∀ (s : Finset (ℤ × ℤ)),
      (∀ z ∈ s, z.2^2=z.1^3+A*z.1+B ∧ |(z.1:ℝ)| ≤ H^2 ∧ |(z.2:ℝ)| ≤ H^3) →
      (s.card : ℝ) ≤ C * H^ε * ((2:ℝ)^rank A B)^α := by
  obtain ⟨C,hC,hg⟩ := partition_growth hε
  obtain ⟨D,hD,hb⟩ := code_uniform.{0,0} (by norm_num) (by norm_num) hr
  refine ⟨C*(D+1),by positivity,?_⟩
  intro H A B hH ha hb' hd s hs
  have := curve_elliptic hd
  obtain ⟨N,hn,hc⟩ := hg H A B hH ha hb' hd
  have hcode : CodeBound (A:=A) (B:=B) (fun _ => True)
      (D * Real.exp ((α * Real.log 2) * Module.finrank ℝ (HeightSpace (curve A B)))) :=
    fun x hu _ hx => hb x hu hx
  exact (count_region (α:=α) (Ω:=fun _ => True)
    hH ha hb' hd hn hc hD
    (positive_exponent (by norm_num) (by norm_num) hr) @hcode s
    (fun z h => ⟨(hs z h).1,(hs z h).2.1,(hs z h).2.2,trivial⟩)).trans_eq (by ring)

/-- Uniform count in any fixed cap of cosine one half. -/
theorem integral_cap_rate {ε α : ℝ} (hε : 0 < ε)
    (hr : CodeRate.rate (1/3) < α * Real.log 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ) (A B : ℤ) [(curve A B).IsElliptic],
    1 ≤ H → |(A:ℝ)| ≤ H^4 → |(B:ℝ)| ≤ H^6 → (short A B).Δ ≠ 0 →
    ∀ (s : Finset (ℤ × ℤ)) (axis : HeightSpace (curve A B)), ‖axis‖ = 1 →
      (∀ z ∈ s, z.2^2=z.1^3+A*z.1+B ∧ |(z.1:ℝ)| ≤ H^2 ∧ |(z.2:ℝ)| ≤ H^3 ∧
        1/2 ≤ ⟪heightDirection (curve A B) (point A B z),axis⟫) →
      (s.card : ℝ) ≤ C * H^ε * ((2:ℝ)^rank A B)^α := by
  obtain ⟨C,hC,hg⟩ := partition_growth hε
  obtain ⟨D,hD,hb⟩ := cap_uniform.{0,0} hr
  refine ⟨C*(D+1),by positivity,?_⟩
  intro H A B _ hH ha hb' hd s axis haxis hs
  obtain ⟨N,hn,hc⟩ := hg H A B hH ha hb' hd
  have hcode : CodeBound (A:=A) (B:=B) (fun x => 1/2 ≤ ⟪x,axis⟫)
      (D * Real.exp ((α * Real.log 2) * Module.finrank ℝ (HeightSpace (curve A B)))) :=
    fun x hu hcap hx => hb x axis haxis hu hcap hx
  exact (count_region (α:=α) (Ω:=fun x => 1/2 ≤ ⟪x,axis⟫)
    hH ha hb' hd hn hc hD
    (positive_exponent (by norm_num) (by norm_num) hr) @hcode s hs).trans_eq (by ring)

/-- The full-sphere exponent used for the cubic field bound. -/
theorem integral_points_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ) (A B : ℤ),
    1 ≤ H → |(A:ℝ)| ≤ H^4 → |(B:ℝ)| ≤ H^6 → (short A B).Δ ≠ 0 →
    ∀ (s : Finset (ℤ × ℤ)),
      (∀ z ∈ s, z.2^2=z.1^3+A*z.1+B ∧ |(z.1:ℝ)| ≤ H^2 ∧ |(z.2:ℝ)| ≤ H^3) →
      (s.card : ℝ) ≤ C * H^ε * ((2:ℝ)^rank A B)^(0.4015:ℝ) := by
  have hr := (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp CodeRate.rate_half
  exact integral_points_rate hε hr

/-- The cap exponent used for reconstruction from a marked projection. -/
theorem integral_cap_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℝ) (A B : ℤ) [(curve A B).IsElliptic],
    1 ≤ H → |(A:ℝ)| ≤ H^4 → |(B:ℝ)| ≤ H^6 → (short A B).Δ ≠ 0 →
    ∀ (s : Finset (ℤ × ℤ)) (axis : HeightSpace (curve A B)), ‖axis‖ = 1 →
      (∀ z ∈ s, z.2^2=z.1^3+A*z.1+B ∧ |(z.1:ℝ)| ≤ H^2 ∧ |(z.2:ℝ)| ≤ H^3 ∧
        1/2 ≤ ⟪heightDirection (curve A B) (point A B z),axis⟫) →
      (s.card : ℝ) ≤ C * H^ε * ((2:ℝ)^rank A B)^(0.1978:ℝ) := by
  have hr : CodeRate.rate (1/3) < 0.1978 * Real.log 2 := by
    linarith [CodeRate.rate_third,Real.log_two_gt_d9]
  exact integral_cap_rate hε hr

#print axioms integral_points_bound
#print axioms integral_cap_bound

end TwoMarked.Repulsion
