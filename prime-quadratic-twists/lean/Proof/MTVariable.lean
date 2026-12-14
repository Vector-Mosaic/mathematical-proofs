import MTPeriodic

/-!
# Analytically varying periodic weights

Use residue indicators to get a single analytic family. For the norm
estimate, freeze the weight at each point and apply uniqueness on the
whole half-plane. Thus the estimate never sums r separate norm bounds.
-/

noncomputable section
namespace PrimeTwists.Moment
open scoped Classical Topology
open Filter

namespace PeriodicSF

variable {r : ℕ} {E : ShortCurve} {x : ℕ → ℂ} {L : ZMod r → ℂ → ℂ}

def basisWeight (j : ZMod r) (k : ℕ) : ℂ := if (k : ZMod r) = j then 1 else 0

theorem basis_periodic (j : ZMod r) : Function.Periodic (basisWeight j) r := by
  intro k
  simp [basisWeight, Nat.cast_add]

theorem basis_norm (j : ZMod r) (k : ℕ) : ‖basisWeight j k‖ ≤ 1 := by
  unfold basisWeight
  split <;> simp

variable [NeZero r]

def interp (L : ZMod r → ℂ → ℂ) (x : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑ j : ZMod r, x j.val * L j t

theorem interp_hasSum (hx : Function.Periodic x r) {t : ℂ}
    (hs : ∀ j, HasSum (fun k : ℕ => if Squarefree k then
      modified E t k * basisWeight j k * (k : ℂ)^(-(3/2+t)) else 0) (L j t)) :
    HasSum (fun k : ℕ => if Squarefree k then
      modified E t k * x k * (k : ℂ)^(-(3/2+t)) else 0) (interp L x t) := by
  have hsum := hasSum_sum (s := Finset.univ)
    (f := fun j : ZMod r => fun k : ℕ => x j.val * (if Squarefree k then
      modified E t k * basisWeight j k * (k : ℂ)^(-(3/2+t)) else 0))
    (a := fun j : ZMod r => x j.val * L j t)
    (fun j _ => (hs j).mul_left _)
  refine hsum.congr_fun fun k => ?_
  by_cases hk : Squarefree k
  · simp only [ite_eq_left hk, basisWeight, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ZMod.val_natCast, hx.map_mod_nat]
    ring
  · simp [hk]

theorem interp_analytic {U : Set ℂ} {h : ℂ → ℕ → ℂ}
    (hh : ∀ k, AnalyticOnNhd ℂ (fun t => h t k) U)
    (hL : ∀ j, AnalyticOnNhd ℂ (L j) U) :
    AnalyticOnNhd ℂ (fun t => interp L (h t) t) U :=
  Finset.analyticOnNhd_fun_sum (f := fun j t => h t j.val * L j t)
    Finset.univ (fun j _ => (hh j.val).mul (hL j))


/-- Uniqueness on the half-plane compares the interpolated function
with the normalized continuation for a fixed periodic weight. -/
theorem interp_eq_scaled (hx : Function.Periodic x r)
    (ha : ∀ j, AnalyticOnNhd ℂ (L j) {t | -1/8 < t.re})
    (hs : ∀ j, ∀ t : ℂ, 2 < t.re → HasSum (fun k : ℕ => if Squarefree k then
      modified E t k * basisWeight j k * (k : ℂ)^(-(3/2+t)) else 0) (L j t))
    {D : ℝ} (hD : 0 < D) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f {t | -1/8 < t.re})
    (hsf : ∀ t : ℂ, 2 < t.re → HasSum (fun k : ℕ => if Squarefree k then
      modified E t k * (x k / D) * (k : ℂ)^(-(3/2+t)) else 0) (f t)) :
    Set.EqOn (interp L x) (fun t => (D : ℂ) * f t) {t | -1/8 < t.re} := by
  have hI : AnalyticOnNhd ℂ (interp L x) {t | -1/8 < t.re} :=
    interp_analytic (h := fun _ => x) (fun _ => analyticOnNhd_const) ha
  refine hI.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const.mul hf) (convex_halfSpace_gt Complex.reLm.isLinear _).isPreconnected
    (z₀ := 3) (by change -1/8 < (3:ℂ).re; norm_num) ?_
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ht₀ : ∀ᶠ t : ℂ in 𝓝 (3 : ℂ), 2 < t.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [ht₀] with t ht
  refine (interp_hasSum hx (L := L) (fun j => hs j t ht)).unique ?_
  refine ((hsf t ht).mul_left (D : ℂ)).congr_fun fun k => ?_
  split
  · field_simp
  · simp


end PeriodicSF

open PeriodicSF

/-- The continuation is analytic for analytic periodic weights on any open
subset of the indicated region. The bound is linear both in the period and
in the uniform norm of the varying weight. -/
theorem squarefree_L_variable {N : ShortCurve → ℕ} {w : ShortCurve → ℤˣ}
    (hmod : ModularInput N w) (E : ShortCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set ℂ, IsOpen U →
      U ⊆ {t | -1/8 < t.re ∧ ‖t‖ < 201} →
      ∀ r : ℕ, 0 < r → ∀ D : ℝ, 0 < D → ∀ h : ℂ → ℕ → ℂ,
      (∀ k, AnalyticOnNhd ℂ (fun t => h t k) U) →
      (∀ t ∈ U, Function.Periodic (h t) r) → (∀ t ∈ U, ∀ k, ‖h t k‖ ≤ D) →
      ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L U ∧
      (∀ t ∈ U, 2 < t.re → L t = ∑' k : ℕ, if Squarefree k then
        modified E t k * h t k * (k : ℂ)^(-(3/2+t)) else 0) ∧
      (∀ t ∈ U, ‖L t‖ ≤ C * (r : ℝ) * D) := by
  obtain ⟨C, hC, hper⟩ := squarefree_L_hasSum hmod E
  refine ⟨C, hC, ?_⟩
  intro U _ hU r hr D hD h hh hp hn
  let : NeZero r := ⟨hr.ne'⟩
  choose L ha hs _ using fun j : ZMod r =>
    hper r hr (basisWeight j) (basis_periodic j) (basis_norm j)
  refine ⟨fun t => interp L (h t) t, interp_analytic hh
    (fun j t ht => ha j t (hU ht).1), ?_, ?_⟩
  · intro t ht ht'
    exact (interp_hasSum (hp t ht) (L := L) (fun j => hs j t ht')).tsum_eq.symm
  · intro t ht
    have hperiod : Function.Periodic (fun k => h t k / (D : ℂ)) r :=
      fun k => congrArg (fun y : ℂ => y / (D : ℂ)) (hp t ht k)
    have hnorm : ∀ k, ‖h t k / (D : ℂ)‖ ≤ 1 := by
      intro k
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
      exact (div_le_one hD).mpr (hn t ht k)
    obtain ⟨f, hf, hsf, hbf⟩ := hper r hr _ hperiod hnorm
    obtain ⟨ht₁, ht₂⟩ := hU ht
    change ‖interp L (h t) t‖ ≤ _
    rw [interp_eq_scaled (hp t ht) ha hs hD hf hsf ht₁, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hD.le, mul_comm D]
    exact mul_le_mul_of_nonneg_right (hbf t ht₁ ht₂) hD.le

#print axioms squarefree_L_variable

end PrimeTwists.Moment
