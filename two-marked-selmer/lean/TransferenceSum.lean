import TransferenceScale
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Finite dyadic summation and the height 1.499 endpoint -/

namespace TwoMarked.Flags

open Finset TwoMarked.Transference
open scoped Classical

/-- Geometric summation over the occupied dyadic bins. No primality or
density bound on P is needed. -/
theorem dyadic_sum (P : Finset ℕ) (f : ℕ → ℝ) {a b c η : ℝ}
    (ha : 0 < a) (hc : 0 ≤ c) (hη : 0 < η)
    (hP : ∀ p ∈ P, a ≤ p ∧ (p : ℝ) ≤ b)
    (hblock : ∀ T : ℝ, a ≤ T → T ≤ b → ∀ Q : Finset ℕ, Q ⊆ P →
      (∀ p ∈ Q, T ≤ p ∧ (p : ℝ) < 2*T) → (∑ p ∈ Q, f p) ≤ c * T^(-η)) :
    (∑ p ∈ P, f p) ≤ c * a^(-η) * (1 - (2 : ℝ)^(-η))⁻¹ := by
  let T (j : ℕ) := a * (2 : ℝ)^j
  have hb : ∀ p ∈ P, ∃ j : ℕ, T j ≤ p ∧ (p : ℝ) < 2 * T j := by
    intro p hp
    have h : 1 ≤ (p : ℝ)/a := (le_div_iff₀ ha).mpr (by simpa using (hP p hp).1)
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h (by norm_num : (1 : ℝ) < 2)
    rw [le_div_iff₀ ha] at hj
    rw [div_lt_iff₀ ha, pow_succ] at hj'
    exact ⟨j, by simpa [T, mul_comm] using hj, by unfold T; linarith⟩
  choose! bin hbin using hb
  have hbin' : ∀ p ∈ P, bin p ∈ P.image bin := fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hbin' f]
  have hq := hasSum_geometric_of_lt_one (by positivity : 0 ≤ (2 : ℝ)^(-η))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  calc
    _ ≤ ∑ j ∈ P.image bin, c * a^(-η) * ((2 : ℝ)^(-η))^j := by
      apply sum_le_sum
      intro j hj
      obtain ⟨p,hp,e⟩ := mem_image.mp hj
      have hat : a ≤ T j := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
      have htb : T j ≤ b := by rw [← e]; exact (hbin p hp).1.trans (hP p hp).2
      have hQ : ∀ q ∈ P.filter (fun q => bin q = j), T j ≤ q ∧ (q : ℝ) < 2 * T j := by
        intro q hq'
        obtain ⟨hq'',hj'⟩ := mem_filter.mp hq'
        rw [← hj']
        exact hbin q hq''
      refine (hblock _ hat htb _ (filter_subset _ _) hQ).trans_eq ?_
      unfold T
      rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_natCast_mul (by norm_num),
        ← Real.rpow_mul_natCast (by norm_num), mul_comm (j : ℝ), mul_assoc]
    _ ≤ _ := by
      rw [← mul_sum, ← hq.tsum_eq]
      exact mul_le_mul_of_nonneg_left
        (hq.summable.sum_le_tsum _ (fun i _ => by positivity)) (by positivity)

/-- Radius required by the flag estimate throughout the height range. -/
theorem radius_1499 {H C τ T : ℝ} (hH : 1 ≤ H) (hC : 1 ≤ C) (hτ : 0 ≤ τ)
    (hT : 0 ≤ T) (ht : T ≤ H^((1499 : ℝ)/1000)) :
    T^((1 : ℝ)/3 + 1/4497) ≤ C * H^((1 : ℝ)/2+4*τ) := by
  have hH' : 0 ≤ H := by linarith
  refine (Real.rpow_le_rpow hT ht (by norm_num : 0 ≤ (1 : ℝ)/3 + 1/4497)).trans ?_
  rw [← Real.rpow_mul hH']
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hC)
  apply Real.rpow_le_rpow_of_exponent_le hH
  linarith

/-- Numerical constant retained by the exact packing calculation. -/
noncomputable def transferenceConstant (C I : ℝ) : ℝ :=
  2 * 14^16 * (32 + I) * C^16 * (1 - (2 : ℝ)^(-(1 : ℝ)/17988))⁻¹

theorem constant_nonneg {C I : ℝ} (hC : 1 ≤ C) (hI : 0 ≤ I) :
    0 ≤ transferenceConstant C I := by
  have h : (2 : ℝ)^(-(1 : ℝ)/17988) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h' := sub_pos.mpr h
  unfold transferenceConstant
  positivity

/-- Small-box incidence input at the explicit radius for one dyad.
The estimate is required only for sets Q in the indicated height range. -/
def Incidence1499 (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p))
    (H β I : ℝ) : Prop :=
  ∀ T : ℝ, H^β ≤ T → T ≤ H^((1499 : ℝ)/1000) →
    ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, T ≤ p ∧ (p : ℝ) < 2*T) →
      let r := T^((1 : ℝ)/3 + 1/35976)
      (∑ p ∈ Q, ∑ x ∈ X p, (N (A x) r : ℝ)) ≤ I * r^16

/-- Complete dyadic summation through exponent 1.499. The output is
normalized by H⁸, including the loss from the enlarged box, and
retains at least half of the saving when 128τ ≤ β/17988. -/
theorem through1499 (P : Finset ℕ) (X : (p : ℕ) → Finset (Flag p))
    {H C I β τ : ℝ}
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hi : 0 ≤ I)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hcost : 128 * τ ≤ β/17988)
    (hP : ∀ p ∈ P, H^β ≤ p ∧ (p : ℝ) ≤ H^((1499 : ℝ)/1000))
    (hI : Incidence1499 P X H β I) :
    (∑ p ∈ P, ∑ x ∈ X p, (N (L x) (C * H^((1 : ℝ)/2+4*τ)) : ℝ)) / H^8 ≤
      transferenceConstant C I * H^(-β/35976) := by
  have hH' : 0 < H := by linarith
  have hC' : 0 < C := by linarith
  let U := C * H^((1 : ℝ)/2+4*τ)
  let c := 2 * (14 : ℝ)^16 * (32 + I) * U^16
  let η : ℝ := 1 / 17988
  let f (p : ℕ) := ∑ x ∈ X p, (N (L x) U : ℝ)
  have hblock : ∀ T : ℝ, H^β ≤ T → T ≤ H^((1499 : ℝ)/1000) →
      ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, T ≤ p ∧ (p : ℝ) < 2*T) →
        (∑ p ∈ Q, f p) ≤ c * T^(-η) := by
    intro T h₁ h₂ Q hQ hq
    have ht := (Real.one_le_rpow hH hβ.le).trans h₁
    have hu := radius_1499 hH hC hτ (show 0 ≤ T by linarith) h₂
    exact dyadic_power Q X hq ht (by norm_num : 0 < (1 : ℝ)/4497) (by norm_num)
      (σ := (1 : ℝ)/35976) (η := η) (by norm_num) (by unfold η; norm_num)
      rfl hu (hI T h₁ h₂ Q hQ hq)
  have hs := dyadic_sum P f (by positivity) (by unfold c U; positivity)
    (by unfold η; norm_num) hP hblock
  apply (div_le_iff₀ (by positivity : 0 < H^8)).mpr
  refine hs.trans ?_
  calc
    _ = transferenceConstant C I * H^(64*τ - β/17988) * H^8 := by
      unfold c U η transferenceConstant
      rw [mul_pow, ← Real.rpow_mul_natCast hH'.le, ← Real.rpow_mul hH'.le]
      rw [show ((1 : ℝ)/2+4*τ) * ↑(16 : ℕ) = 64*τ + 8 by ring,
        show β * -((1 : ℝ)/17988) = - (β / 17988) by ring, neg_div]
      rw [Real.rpow_add hH', sub_eq_add_neg (64*τ), Real.rpow_add hH']
      rw [show H^(8 : ℝ) = H^(8 : ℕ) by exact_mod_cast Real.rpow_natCast H 8]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (constant_nonneg hC hi)
      apply Real.rpow_le_rpow_of_exponent_le hH
      linarith

open Filter Topology

/-- With fixed cost parameters a uniform incidence bound gives a genuinely
vanishing normalized count, with the sets allowed to vary with height. -/
theorem limit1499 (P : ℝ → Finset ℕ) (X : ℝ → (p : ℕ) → Finset (Flag p))
    {C I β τ : ℝ} (hC : 1 ≤ C) (hi : 0 ≤ I)
    (hβ : 0 < β) (hτ : 0 ≤ τ) (hcost : 128 * τ ≤ β/17988)
    (hP : ∀ᶠ H in atTop, ∀ p ∈ P H, H^β ≤ p ∧ (p : ℝ) ≤ H^((1499 : ℝ)/1000))
    (hI : ∀ᶠ H in atTop, Incidence1499 (P H) (X H) H β I) :
    Tendsto (fun H : ℝ =>
      (∑ p ∈ P H, ∑ x ∈ X H p, (N (L x) (C * H^((1 : ℝ)/2+4*τ)) : ℝ)) / H^8)
      atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by positivity : 0 < β/35976)).const_mul
    (transferenceConstant C I)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with H _
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hP, hI] with H hH hP' hI'
    simpa only [neg_div] using through1499 (P H) (X H) hH hC hi hβ hτ hcost hP' hI'

end TwoMarked.Flags

#print axioms TwoMarked.Flags.through1499
#print axioms TwoMarked.Flags.limit1499
