import RealCountShear

/-! # Coordinate weights under tensor operations -/
open Matrix Finset
noncomputable section
namespace TwoMarked.RealCount

open Orbit

theorem hi_coord (i j : Fin 2) : hi (coord (i,j)) = i :=
  congrArg Prod.fst (coord.symm_apply_apply (i,j))

theorem lo_coord (i j : Fin 2) : lo (coord (i,j)) = j :=
  congrArg Prod.snd (coord.symm_apply_apply (i,j))

lemma transform_entry {R : Type} [CommRing R] (g : Fin 4 → Orbit.Small R)
    (B : Mat R) (s : Index) :
    coef (transform g B) s =
      ∑ c : Fin 4, ∑ r : Fin 4, (∏ i, g i (bit s i) (bit (subsetOf r c) i)) *
        coef B (subsetOf r c) := by
  have h (r c : Fin 4) : ∀ s' : Index, pos s' = (r,c) →
      pair (g 0) (g 1) (pos s).1 r * B r c * pair (g 2) (g 3) (pos s).2 c =
        (∏ i, g i (bit s i) (bit s' i)) * coef B s' := by
    intro s' he
    have hr : (pos s').1 = r := congrArg Prod.fst he
    have hc : (pos s').2 = c := congrArg Prod.snd he
    rw [← hr, ← hc]
    simp only [coef,pos,pair,Matrix.of_apply,hi_coord,lo_coord,Fin.prod_univ_four]
    ring
  unfold transform
  rw [coef,Matrix.mul_apply]
  apply sum_congr rfl
  intro c _
  rw [Matrix.mul_apply,sum_mul,Matrix.transpose_apply]
  exact sum_congr rfl (fun r _ => h r c _ (pos_subsetOf r c))

def slotFactor (j : Shape) (s : Index) (i : Fin 4) : ℝ :=
  if i ∈ s then ((2:ℝ)^j i)^2 else 1

lemma slotFactor_pos (j : Shape) (s : Index) (i : Fin 4) : 0 < slotFactor j s i := by
  unfold slotFactor
  split <;> positivity

lemma prod_slotFactor (j : Shape) (s : Index) :
    ∏ i, slotFactor j s i = weightFactor j s := by
  simp only [slotFactor,prod_ite_mem,univ_inter,weightFactor,Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat]

lemma lower_weight {j n : Shape} (hn : n ∈ shears j) (s t : Index) (i : Fin 4) :
    |(lower (param n i) (bit s i) (bit t i) : ℝ)| * slotFactor j t i ≤ slotFactor j s i := by
  have hu : n i < (2 ^ j i)^2 :=
    mem_range.mp (Fintype.mem_piFinset.mp hn i)
  have hc : (n i : ℝ) ≤ ((2:ℝ)^j i)^2 := by exact_mod_cast hu.le
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp [bit,slotFactor,hs,ht,lower,param,hc]

lemma lower_entry {C : ℝ} (hC : 0 < C) {j n : Shape} (hn : n ∈ shears j)
    {B : Mat ℤ} (hb : ∀ s, |(↑(coef B s) : ℝ)| ≤ width C j s) (s t : Index) :
    |(((∏ i, lower (param n i) (bit s i) (bit t i)) * coef B t : ℤ) : ℝ)| ≤ width C j s := by
  have h : (∏ i, |(lower (param n i) (bit s i) (bit t i) : ℝ)| * slotFactor j t i) ≤
      ∏ i, slotFactor j s i := by
    gcongr ∏ i, ?_ with i
    · exact fun i _ => mul_nonneg (abs_nonneg _) (slotFactor_pos j t i).le
    · exact lower_weight hn s t i
  rw [prod_mul_distrib, prod_slotFactor, prod_slotFactor] at h
  rw [Int.cast_mul, abs_mul, Int.cast_prod, Finset.abs_prod]
  apply (mul_le_mul_of_nonneg_left (hb t) (prod_nonneg (by intros; exact abs_nonneg _))).trans
  rw [width, width,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (div_nonneg hC.le (D_pos j).le)

theorem shear_width {C : ℝ} (hC : 0 < C) {j n : Shape} (hn : n ∈ shears j)
    {B : Mat ℤ} (hb : ∀ s, |(↑(coef B s) : ℝ)| ≤ width C j s) (s : Index) :
    |(↑(coef (shift (param n) • B) s) : ℝ)| ≤ width (16*C) j s := by
  rw [G'.smul_def, transform_entry, Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _c : Fin 4, ∑ _r : Fin 4, width C j s := by
      apply sum_le_sum
      intro c _
      rw [Int.cast_sum]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun r _ => lower_entry hC hn hb s (subsetOf r c))
    _ = _ := by simp [width]; ring

end TwoMarked.RealCount

