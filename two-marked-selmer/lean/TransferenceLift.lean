import TransferenceFlags

/-! # Independence of the integral lift in the squared-value test -/

namespace TwoMarked.Flags

open Finset TwoMarked.Transference
open scoped Classical

variable {p : ℕ}

/-- Each pair of columns (lift, alt) is unimodular. These are the
coordinates with respect to those columns. -/
def first (ℓ : Flag p) (y : Inputs) (i : Fin 4) : ℤ :=
  match ℓ i with
  | some _ => y i 0
  | none => y i 1

def second (ℓ : Flag p) (y : Inputs) (i : Fin 4) : ℤ :=
  match ℓ i with
  | some a => y i 1 - (a.val : ℤ) * y i 0
  | none => y i 0

theorem decompose (ℓ : Flag p) (y : Inputs) (i : Fin 4) (j : Fin 2) :
    y i j = second ℓ y i * alt ℓ i j + first ℓ y i * lift ℓ i j := by
  cases e : ℓ i <;> fin_cases j <;> simp [lift, alt, first, second, e]
  ring

/-- Direct, coordinate-free congruence description of a projective lift.
In each slot, y reduces to a unit multiple of the standard representative. -/
def IsLift (ℓ : Flag p) (y : Inputs) : Prop :=
  ∀ i, ∃ a : ℤ, IsCoprime a (p : ℤ) ∧
    ∀ j, (p : ℤ) ∣ y i j - a * lift ℓ i j

theorem lift_coordinates {ℓ : Flag p} {y : Inputs} (hy : IsLift ℓ y) (i : Fin 4) :
    IsCoprime (first ℓ y i) (p : ℤ) ∧ (p : ℤ) ∣ second ℓ y i := by
  obtain ⟨a,ha,h⟩ := hy i
  have h₀ := h 0
  have h₁ := h 1
  cases e : ℓ i <;> simp [lift, first, second, e] at h₀ h₁ ⊢
  · obtain ⟨b,hb⟩ := h₁
    rw [sub_eq_iff_eq_add.mp hb, add_comm]
    exact ⟨ha.add_mul_left_left b, h₀⟩
  · rename_i z
    constructor
    · obtain ⟨b,hb⟩ := h₀
      rw [sub_eq_iff_eq_add.mp hb, add_comm]
      exact ha.add_mul_left_left b
    · convert dvd_sub h₁ (dvd_mul_of_dvd_right h₀ (z.val : ℤ)) using 1
      ring

theorem homogeneous_expansion (v : Vec 16) (ℓ : Flag p) (y : Inputs) :
    eval v y = ∑ J ∈ (univ : Finset (Fin 4)).powerset,
      (∏ i ∈ J, second ℓ y i) * (∏ i ∈ univ \ J, first ℓ y i) *
        eval v (columns ℓ J) := by
  unfold eval
  simp only [Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 4)).powerset)]
  apply sum_congr rfl
  intro a _
  simp_rw [decompose ℓ y]
  rw [prod_add, Finset.mul_sum]
  apply sum_congr rfl
  intro J _
  have hJ : (∏ i, columns ℓ J i (a i)) =
      (∏ i ∈ J, alt ℓ i (a i)) * ∏ i ∈ univ \ J, lift ℓ i (a i) := by
    rw [← prod_mul_prod_compl J (fun i => columns ℓ J i (a i))]
    congr 1
    · exact prod_congr rfl (fun i h => by simp [columns,h])
    · change (∏ i ∈ univ \ J, _) = _
      exact prod_congr rfl (fun i h => by simp [columns,(mem_sdiff.mp h).2])
  rw [hJ, prod_mul_distrib, prod_mul_distrib]
  ring

/-- The value modulo p² at any lift equals the standard value times the
four projective scaling factors.  Only the derivative conditions are
needed to kill the singleton-coordinate terms of the expansion. -/
theorem lift_mod_square {v : Vec 16} {ℓ : Flag p} {y : Inputs}
    (hy : IsLift ℓ y) (hd : ∀ i, (p : ℤ) ∣ eval v (tangent ℓ i)) :
    (p : ℤ)^2 ∣ eval v y - (∏ i, first ℓ y i) * eval v (lift ℓ) := by
  rw [homogeneous_expansion v ℓ y, ← add_sum_erase _ _ (show ∅ ∈
    (univ : Finset (Fin 4)).powerset by simp)]
  simp only [prod_empty, one_mul, sdiff_empty, columns_empty, add_sub_cancel_left]
  apply dvd_sum
  intro J hJ
  have hn := (mem_erase.mp hJ).1
  by_cases h : J.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    rw [columns_singleton, prod_singleton, sq]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (lift_coordinates hy i).2 _) (hd i)
  · have h₀ : J.card ≠ 0 := fun hzero => hn (card_eq_zero.mp hzero)
    have h₂ : 2 ≤ J.card := by omega
    have hprod : (p : ℤ)^J.card ∣ ∏ i ∈ J, second ℓ y i := by
      rw [← prod_const]
      exact prod_dvd_prod_of_dvd _ _ (fun i _ => (lift_coordinates hy i).2)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_trans (pow_dvd_pow _ h₂) hprod) _) _

/-- Hence the extra value test has the same answer for every projective
lift, including arbitrary scaled representatives of the four points. -/
theorem lift_independent {v : Vec 16} {ℓ : Flag p} {y : Inputs}
    (hy : IsLift ℓ y) (hv : v ∈ A ℓ) :
    (p : ℤ)^2 ∣ eval v y ↔ v ∈ L ℓ := by
  obtain ⟨_, hd⟩ := mem_A.mp hv
  have hmod := lift_mod_square hy hd
  have hcop : IsCoprime (∏ i, first ℓ y i) (p : ℤ) :=
    IsCoprime.prod_left (fun i _ => (lift_coordinates hy i).1)
  constructor
  · intro h
    apply mem_L.mpr
    refine ⟨hcop.pow_right.symm.dvd_of_dvd_mul_left ?_,hd⟩
    simpa only [sub_sub_cancel] using dvd_sub h hmod
  · intro h
    have hv' := (mem_L.mp h).1
    simpa only [sub_add_cancel] using dvd_add hmod
      (dvd_mul_of_dvd_right hv' (∏ i, first ℓ y i))

end TwoMarked.Flags

#print axioms TwoMarked.Flags.lift_independent

