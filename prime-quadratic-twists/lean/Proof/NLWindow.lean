import NLFar
import ITAgreement

/-!
# Continuation across the right edge of the strip

For fixed Re z = 12 the two t-regions overlap and cover the entire
window. The continued and original character sums agree on the overlap.
The factor exp(z²) absorbs the exponential growth in the height of z.
-/

noncomputable section
namespace PrimeTwists.Moment
open Filter Metric Set
open scoped Classical Topology

private theorem increase_bound {A C : ℝ} (hC : 0 < C) (h : A ≤ C) (z : ℂ) :
    A * Real.exp (A * ‖z‖) ≤ C * Real.exp (C * ‖z‖) :=
  mul_le_mul h (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    (Real.exp_pos _).le hC.le

/-- The patch is locally equal to either representation wherever that
representation is analytic, including along the boundary of the other one. -/
private theorem inner_window {w : ShortCurve → ℤˣ} (hmod : ModularInput conductor w)
    (E : ShortCurve) (M : ℕ) [NeZero M] (h8 : 8 ∣ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = 12 → ∀ ψ : DirichletCharacter ℂ M,
      ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L windowT ∧
        (∀ t ∈ windowT, ‖L t‖ ≤ C * Real.exp (C * ‖z‖)) ∧
        ∀ t ∈ nearT z, L t = innerN E M ψ z t := by
  obtain ⟨A,hA,ha⟩ := innerN_near E M
  obtain ⟨B,_,hb⟩ := innerN_far hmod E M h8
  have hC : 0 < max A B := hA.trans_le (le_max_left _ _)
  refine ⟨max A B,hC,?_⟩
  intro z hz ψ
  obtain ⟨hn,hn'⟩ := ha ψ z (by linarith) hz.le
  obtain ⟨F,hf,hf',he⟩ := hb ψ z hz
  let L (t : ℂ) := if t ∈ nearT z then innerN E M ψ z t else F t
  have hw : IsOpen windowT := by
    have h₁ : IsOpen {t : ℂ | -(1/8) < t.re} := isOpen_lt continuous_const Complex.continuous_re
    have h₂ : IsOpen {t : ℂ | ‖t‖ < 201} := isOpen_lt continuous_norm continuous_const
    exact h₁.inter h₂
  have hno : IsOpen (nearT z) := hw.inter
    (show IsOpen {t : ℂ | -2 < (1+t-z).re} from isOpen_lt continuous_const (by fun_prop))
  have hfo : IsOpen (farT z) := hw.inter
    (show IsOpen {t : ℂ | (1+t-z).re < -3/2} from isOpen_lt (by fun_prop) continuous_const)
  have hne : EqOn (innerN E M ψ z) L (nearT z) :=
    fun _ ht => (ite_eq_left ht).symm
  have hfe : EqOn F L (farT z) := by
    intro t ht
    unfold L
    split
    · exact he t ht ‹_›
    · rfl
  have cover (t : ℂ) (ht : t ∈ windowT) : t ∈ nearT z ∨ t ∈ farT z := by
    rcases lt_or_ge (-2) (1+t-z).re with h|h
    · exact Or.inl ⟨ht,h⟩
    · exact Or.inr ⟨ht,by linarith⟩
  refine ⟨L,?_,?_,fun _ ht => (hne ht).symm⟩
  · intro t ht
    exact (cover t ht).elim (hn.congr hno hne t) (hf.congr hfo hfe t)
  · intro t ht
    rcases cover t ht with h|h
    · rw [← hne h]
      exact (hn' t h).trans (increase_bound hC (le_max_left _ _) z)
    · rw [← hfe h]
      exact (hf' t h).trans (increase_bound hC (le_max_right _ _) z)

/-- On the line Re z = 12 one has Re(z²) = 288 − ‖z‖². -/
private theorem edge_gaussian (C : ℝ) {z t : ℂ} (hz : z.re = 12) (ht : t ∈ windowT) :
    ‖t+z‖ * ‖Complex.exp (z^2)‖ * Real.exp (C * ‖z‖) ≤
      Real.exp (489 + ((C+1)/2)^2) := by
  have h₁ : ‖t+z‖ ≤ Real.exp (201+‖z‖) := by
    apply (norm_add_le _ _).trans
    exact le_trans (by linarith [ht.2]) (Real.add_one_le_exp (201+‖z‖))
  have h₂ : (z^2).re = 288 - ‖z‖^2 := by
    have he := Complex.sq_norm_sub_sq_re z
    rw [hz] at he
    rw [sq, Complex.mul_re, hz]
    nlinarith
  rw [Complex.norm_exp, h₂]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
    (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [sq_nonneg (‖z‖ - (C+1)/2)]

private theorem edge_bound (E : ShortCurve) (M : ℕ) [NeZero M]
    {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, z.re = 12 → ∀ t ∈ windowT,
      ‖secondFactor E M z t‖ * (C * Real.exp (C * ‖z‖)) ≤ D := by
  obtain ⟨A,hA,ha⟩ := arch_bound E
  obtain ⟨B,hB,hb⟩ := omitEuler_bound E M
  obtain ⟨Z,hZ,hh⟩ := zetaAway_bound M
  refine ⟨Real.exp (489 + ((C+1)/2)^2) * A * B * Z * C,by positivity,?_⟩
  intro z hz t ht
  have h₁ := ha z (by linarith) hz.le
  have h₂ := hb (-z) (by rw [Complex.neg_re,hz]; norm_num)
  have h₃ := hh (2+2*t+2*z) (by simp; linarith [ht.1])
  simp only [secondFactor, norm_mul]
  rw [show ‖t+z‖ * ‖Complex.exp (z^2)‖ * ‖arch E z‖ * ‖omitEuler E M (-z)‖ *
      ‖zetaAway M (2+2*t+2*z)‖ * (C * Real.exp (C * ‖z‖)) =
      ‖t+z‖ * ‖Complex.exp (z^2)‖ * Real.exp (C * ‖z‖) * ‖arch E z‖ *
        ‖omitEuler E M (-z)‖ * ‖zetaAway M (2+2*t+2*z)‖ * C by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul
    (mul_le_mul (edge_gaussian C hz ht) h₁ (norm_nonneg _) (by positivity))
    h₂ (norm_nonneg _) (by positivity)) h₃ (norm_nonneg _) (by positivity)) hC.le

/-- The right edge continues in the second variable across the entire
window, with one bound independent of height and of the point in the window. -/
theorem second_window {w : ShortCurve → ℤˣ} (hmod : ModularInput conductor w)
    (E : ShortCurve) (M : ℕ) [NeZero M] (h8 : 8 ∣ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re = 12 → ∃ L : ℂ → ℂ,
      AnalyticOnNhd ℂ L windowT ∧ (∀ t ∈ windowT, ‖L t‖ ≤ C) ∧
      secondSide E M z =ᶠ[𝓝 100] L := by
  obtain ⟨A,hA,ha⟩ := inner_window hmod E M h8
  obtain ⟨D,hD,hd⟩ := edge_bound E M hA
  refine ⟨(Fintype.card (DirichletCharacter ℂ M) : ℝ) * D,by positivity,?_⟩
  intro z hz
  choose F hF hb he using ha z hz
  let f (ψ : DirichletCharacter ℂ M) (t : ℂ) :=
    (if ψ^2 = 1 then (1:ℂ) else 0) * F ψ t
  refine ⟨fun t => secondFactor E M z t * ∑ ψ, f ψ t,?_,?_,?_⟩
  · exact (analytic_secondFactor E M (by linarith : 10 < z.re)).mul
      (Finset.analyticOnNhd_fun_sum (f := f) _
        (fun ψ _ => analyticOnNhd_const.mul (hF ψ)))
  · intro t ht
    dsimp only
    rw [Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    refine le_trans (Finset.sum_le_sum (g := fun _ => D) ?_) (by simp)
    intro ψ _
    unfold f
    split
    · rw [one_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hb ψ t ht) (norm_nonneg _)).trans (hd z hz t ht)
    · simpa using hD.le
  · filter_upwards [ball_mem_nhds (100:ℂ) (by norm_num : (0:ℝ) < 1)] with t ht
    have hn : t ∈ nearT z := ball_subset_nearT hz.le ht
    simp only [secondSide, f, he _ t hn]

#print axioms second_window

end PrimeTwists.Moment
