import Mathlib

/-!
# Fractions with a prescribed lower row

In a rectangular array of `(m,k)` we discard points for which `m`
and `1 + N*k` share a divisor. The bound works without any estimate
for primes.
-/

noncomputable section
namespace PrimeTwists.Moment
open Finset

variable (N R : ℕ)

private def box : Finset (ℕ × ℕ) :=
  Icc (R / 8 + 1) R ×ˢ range (8*R)

def rows : Finset (ℕ × ℕ) :=
  (box R).filter fun i => i.1.Coprime (1 + N*i.2)

theorem mem_rows {i : ℕ × ℕ} :
    i ∈ rows N R ↔ R / 8 < i.1 ∧ i.1 ≤ R ∧ i.2 < 8*R ∧ i.1.Coprime (1+N*i.2) := by
  simp only [rows, box, mem_filter, mem_product, mem_Icc, mem_range, Nat.succ_le_iff, and_assoc]

theorem coprime_num (k : ℕ) : (1 + N*k).Coprime N := by
  simp

private def bad (d : ℕ) : Finset (ℕ × ℕ) :=
  (box R).filter fun i => d ∣ i.1 ∧ d ∣ 1 + N * i.2

private theorem bad_bound (d : ℕ) (hd : 2 ≤ d) (hr : d ≤ R) :
    ((bad N R d).card : ℝ) ≤ 9 * (R : ℝ)^2 / (d : ℝ)^2 := by
  have hd' : 0 < d := by omega
  have hcard : (bad N R d).card ≤ (R/d) * (8*R/d + 1) := by
    let f : ℕ × ℕ → ℕ × ℕ := fun i => (i.1/d, i.2/d)
    have hb : (bad N R d).card ≤ (Icc 1 (R/d) ×ˢ Icc 0 (8*R/d)).card := by
      apply card_le_card_of_injOn f
      · intro i hi
        simp only [bad, mem_coe, mem_filter, box, mem_product, mem_Icc, mem_range] at hi
        obtain ⟨⟨⟨hm,hm'⟩,hk⟩,hdm,_⟩ := hi
        exact mem_product.mpr ⟨mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd').mpr (by
          rw [one_mul]; exact Nat.le_of_dvd (by omega) hdm), Nat.div_le_div_right hm'⟩,
          mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right hk.le⟩⟩
      · intro i hi j hj hij
        obtain ⟨_,hdi,hki⟩ := mem_filter.mp hi
        obtain ⟨_,hdj,hkj⟩ := mem_filter.mp hj
        have h₁ : i.1/d = j.1/d := congrArg Prod.fst hij
        have h₂ : i.2/d = j.2/d := congrArg Prod.snd hij
        have hmod : 1+N*i.2 ≡ 1+N*j.2 [MOD d] :=
          (Nat.modEq_zero_iff_dvd.mpr hki).trans (Nat.modEq_zero_iff_dvd.mpr hkj).symm
        have hco := Nat.Coprime.of_dvd_left hki (coprime_num N i.2)
        have he : i.2 % d = j.2 % d :=
          Nat.ModEq.cancel_left_of_coprime hco (Nat.ModEq.add_left_cancel' 1 hmod)
        apply Prod.ext
        · exact (Nat.div_mul_cancel hdi).symm.trans
            ((congrArg (· * d) h₁).trans (Nat.div_mul_cancel hdj))
        · calc
            i.2 = i.2 % d + d * (i.2/d) := (Nat.mod_add_div _ _).symm
            _ = j.2 % d + d * (j.2/d) := by rw [he, h₂]
            _ = j.2 := Nat.mod_add_div _ _
    simpa only [card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.sub_zero] using hb
  have hh : (bad N R d).card * d^2 ≤ 9 * R^2 := calc
    _ ≤ R/d * (8*R/d + 1) * d^2 := Nat.mul_le_mul_right _ hcard
    _ = (R/d * d) * (8*R/d*d + d) := by ring
    _ ≤ R * (8*R + R) := Nat.mul_le_mul (Nat.div_mul_le_self _ _)
      (Nat.add_le_add (Nat.div_mul_le_self _ _) hr)
    _ = _ := by ring
  exact (le_div_iff₀ (by positivity : 0 < (d : ℝ)^2)).mpr (by exact_mod_cast hh)

private theorem sieve :
    (∑ d ∈ Ico 2 (R+1), 1 / (d : ℝ)^2) ≤ 2 / 3 := by
  by_cases h : 2 ≤ R+1
  · let F : ℕ → ℝ := fun d => -2 / (2*(d : ℝ) - 1)
    calc
      _ ≤ ∑ d ∈ Ico 2 (R+1), (F (d+1) - F d) := by
        apply sum_le_sum
        intro d hd
        have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast (mem_Ico.mp hd).1
        dsimp [F]
        push_cast
        have hp : 0 < (d : ℝ) := by linarith
        have h₁ : 0 < 2*(d : ℝ) - 1 := by linarith
        have h₂ : 0 < 2*((d : ℝ) + 1) - 1 := by linarith
        rw [show -2 / (2 * ((d:ℝ)+1) - 1) - -2 / (2*(d:ℝ)-1) =
          4 / ((2 * ((d:ℝ)+1) - 1) * (2*(d:ℝ)-1)) by field_simp; ring,
          div_le_div_iff₀ (by positivity) (mul_pos h₂ h₁)]
        nlinarith
      _ = F (R+1) - F 2 := sum_Ico_sub F h
      _ ≤ _ := by
        have hneg : F (R+1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num)
          (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) R)])
        have h2 : F 2 = -2/3 := by norm_num [F]
        linarith
  · rw [Ico_eq_empty_of_le (by omega), sum_empty]
    norm_num

theorem card_rows : R^2 ≤ (rows N R).card := by
  let S := (box R).filter fun i => ¬i.1.Coprime (1 + N*i.2)
  have hs : S ⊆ (Ico 2 (R+1)).biUnion (bad N R) := by
    intro i hi
    obtain ⟨hib,hc⟩ := mem_filter.mp hi
    let d := i.1.gcd (1+N*i.2)
    have hm := (mem_Icc.mp (mem_product.mp hib).1)
    have hd : d ≠ 1 := hc
    have hp : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hd1 : d ∣ i.1 := Nat.gcd_dvd_left _ _
    have hd2 := Nat.le_of_dvd (by omega : 0 < i.1) hd1
    exact mem_biUnion.mpr ⟨d, mem_Ico.mpr (by omega), mem_filter.mpr
      ⟨hib,hd1,Nat.gcd_dvd_right _ _⟩⟩
  have hS : (S.card : ℝ) ≤ 6 * (R : ℝ)^2 := calc
    _ ≤ ∑ d ∈ Ico 2 (R+1), ((bad N R d).card : ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ d ∈ Ico 2 (R+1), 9 * (R : ℝ)^2 / (d : ℝ)^2 := by
      apply sum_le_sum
      intro d hd
      exact bad_bound N R d (mem_Ico.mp hd).1 (Nat.le_of_lt_succ (mem_Ico.mp hd).2)
    _ = 9 * (R : ℝ)^2 * ∑ d ∈ Ico 2 (R+1), 1 / (d : ℝ)^2 := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ 9 * (R : ℝ)^2 * (2/3) :=
      mul_le_mul_of_nonneg_left (sieve R) (by positivity)
    _ = _ := by ring
  have hS' : S.card ≤ 6 * R^2 := by exact_mod_cast hS
  have hb : 7 * R^2 ≤ (box R).card := by
    simp only [box, card_product, Nat.card_Icc, card_range]
    calc
      _ = 7 * R * R := by ring
      _ ≤ (R+1-(R/8+1))*8*R := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have he : (rows N R).card + S.card = (box R).card :=
    card_filter_add_card_filter_not _
  omega

#print axioms card_rows

end PrimeTwists.Moment
