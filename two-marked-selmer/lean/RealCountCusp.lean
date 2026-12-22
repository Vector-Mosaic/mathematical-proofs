import RealCountTri

/-! # Total number of irreducible exceptional orbits
The estimate is over distinct integral orbits. The savings come from lower
shears and the elementary restrictions on zero entries in each of four slots.
-/
open Filter Finset Topology
noncomputable section
namespace TwoMarked.RealCount
open Orbit

variable {X : Type} {S : Finset X} {j : X → Shape} {B : X → Mat ℤ} {C : ℝ}

theorem ReducedFamily.restrict {T : Finset X} (F : ReducedFamily S j B C) (h : T ⊆ S) :
    ReducedFamily T j B C :=
  ⟨F.positive, fun x hx => F.regular x (h hx), fun x hx y hy =>
    F.separate x (h hx) y (h hy),fun x hx => F.bound x (h hx)⟩

theorem ReducedFamily.cusp_by_slots (F : ReducedFamily S j B C)
    (h0 : ∀ x ∈ S, coef (B x) ∅ = 0) (hn : ∀ x ∈ S, NoFirstRoot (B x))
    (Z : Index) (hz : ∀ x ∈ S, badSlots (B x) = Z) :
    (S.card : ℝ) ≤ ((Nat.log 2 ⌊C⌋₊ : ℝ)+1)^4 * (3^16 * (16*C)^15) := by
  have hc := zero_lt_one.trans_le F.positive
  have hp : 1 ≤ 16*C := by linarith [F.positive]
  have hsh : ∀ k ∈ S.image j, ∀ i, (2:ℝ)^k i ≤ C := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact shape_bound (hn x hx) (h0 x hx) hc (F.bound x hx)
  rw [count_by_shapes S j]
  calc
    _ ≤ ∑ _k ∈ S.image j, 3^16 * (16*C)^15 := by
      apply sum_le_sum
      intro k hk
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
      have hpat : Pattern (16*C) (j x) (zeros Z) := by
        rw [← hz x hx]
        exact forced_pattern (hn x hx) (h0 x hx) (fun s =>
          (F.bound x hx s).trans (width_scale hc _ _))
      apply cusp_box_bound hp (j x) _ _ hpat (shearImage B) _ (F.lift_mem _) _ (F.lift_inj _)
      · intro i hi
        rw [← hz x hx,singleton_mem_zeros,mem_badSlots] at hi
        exact (F.entry hx hi).trans (width_scale hc _ _)
      · intro y hy n _ s hs
        have hy' := (mem_filter.mp hy).1
        rw [← hz y hy'] at hs
        exact forced_zero (h0 y hy') _ _ hs
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_shapes _ C hsh

def cuspCost (C : ℝ) : ℝ :=
  16 * (((Nat.log 2 ⌊C⌋₊ : ℝ)+1)^4 * (3^16 * (16*C)^15))

theorem ReducedFamily.cusp_upper (F : ReducedFamily S j B C)
    (h0 : ∀ x ∈ S, coef (B x) ∅ = 0) (hn : ∀ x ∈ S, NoFirstRoot (B x)) :
    (S.card : ℝ) ≤ cuspCost C := by
  let V (Z : Index) := S.filter (fun x => badSlots (B x) = Z)
  have he : (S.card : ℝ) = ∑ Z : Index, ((V Z).card : ℝ) := by
    simpa [V] using (sum_fiberwise S (fun x => badSlots (B x)) (fun _ => (1:ℝ))).symm
  rw [he]
  calc
    _ ≤ ∑ _Z : Index, ((Nat.log 2 ⌊C⌋₊ : ℝ)+1)^4 * (3^16 * (16*C)^15) := by
      apply sum_le_sum
      intro Z _
      have hs : V Z ⊆ S := filter_subset _ _
      exact (F.restrict hs).cusp_by_slots (fun x hx => h0 x (hs hx))
        (fun x hx => hn x (hs hx)) Z (fun _ hx => (mem_filter.mp hx).2)
    _ = _ := by simp [cuspCost]


lemma tendsto_dyadic_log_ratio :
    Tendsto (fun C : ℝ => ((Nat.log 2 ⌊C⌋₊ : ℝ)+1)^4 / C) atTop (𝓝 0) := by
  let k := fun C : ℝ => Nat.log 2 ⌊C⌋₊
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (2^n : ℕ))]
      with C hC
    exact Nat.le_log_of_pow_le (by decide) hC
  have hh := (tendsto_pow_const_div_const_pow_of_one_lt 4 (show (1:ℝ)<2 by norm_num)).comp
    ((tendsto_add_atTop_nat 1).comp hk)
  have he : Tendsto (fun C : ℝ => ((k C : ℝ)+1)^4 / 2^(k C)) atTop (𝓝 0) := by
    have hf := hh.const_mul 2
    simp only [mul_zero, Function.comp_def, Nat.cast_add, Nat.cast_one,pow_succ] at hf
    refine hf.congr (fun C => ?_)
    field_simp
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with C hC
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with C hC
    have h : 0 < ⌊C⌋₊ := Nat.floor_pos.mpr hC
    have hu : (2:ℝ)^k C ≤ C :=
      le_trans (by exact_mod_cast Nat.pow_log_le_self 2 h.ne') (Nat.floor_le (by linarith))
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hu

theorem tendsto_cusp : Tendsto (fun C : ℝ => cuspCost C / C^16) atTop (𝓝 0) := by
  have h := tendsto_dyadic_log_ratio.const_mul (16 * (3^16 * 16^15))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with C hC
  unfold cuspCost
  field_simp

end TwoMarked.RealCount


