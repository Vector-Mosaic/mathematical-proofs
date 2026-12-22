import IncidenceGramSelectOne
import TransferencePencilArithmetic

/-! # Finite covers, rank-one defects and the all-isotropic case -/
noncomputable section
open Finset
open scoped Classical
namespace TwoMarked.Incidence.Gram

variable {P Q : IMat → Prop} {a b : ℝ}

theorem BoxCount.include_subset (h : BoxCount P a) (le : ∀ X, Q X → P X) :
    BoxCount Q a := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := h hε
  exact ⟨C,hC, fun r hr S hs => hb r hr S
    (fun X hx => ⟨(hs X hx).1,le X (hs X hx).2⟩)⟩

theorem BoxCount.increase (h : BoxCount P a) (le : a ≤ b) : BoxCount P b := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := h hε
  refine ⟨C,hC,fun r hr S hs => (hb r hr S hs).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) hC.le

theorem BoxCount.union (p : BoxCount P a) (q : BoxCount Q a) :
    BoxCount (fun X => P X ∨ Q X) a := by
  intro ε hε
  obtain ⟨C,hC,hp⟩ := p hε
  obtain ⟨D,hD,hq⟩ := q hε
  refine ⟨C+D,by positivity,?_⟩
  intro r hr S hs
  have p' := hp r hr (S.filter P) (fun X hx =>
    ⟨(hs X (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)
  have q' := hq r hr (S.filter Q) (fun X hx =>
    ⟨(hs X (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩)
  have hsub : S ⊆ S.filter P ∪ S.filter Q := by
    intro X hx
    exact mem_union.mpr ((hs X hx).2.imp (fun h => mem_filter.mpr ⟨hx,h⟩)
      (fun h => mem_filter.mpr ⟨hx,h⟩))
  rw [add_mul]
  exact le_trans (by exact_mod_cast (card_le_card hsub).trans (card_union_le ..))
    (add_le_add p' q')

theorem BoxCount.pull (p : BoxCount P a) :
    BoxCount (fun X => ∃ c, P (changeRows c * X)) a := by
  intro ε hε
  obtain ⟨C,hC,hp⟩ := p hε
  refine ⟨18 * (C * (4:ℝ)^(a+ε)),by positivity,?_⟩
  intro r hr S hs
  let U := fun c => S.filter fun X => P (changeRows c * X)
  have cover : S ⊆ univ.biUnion U := by
    intro X hx
    obtain ⟨c,hc⟩ := (hs X hx).2
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨hx,hc⟩⟩
  have hb (c : Choice) : ((U c).card:ℝ) ≤ C * (4*r)^(a+ε) := by
    let f := fun X => changeRows c * X
    have h := hp (4*r) (by linarith) ((U c).image f) (by
      intro Y hy
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨h1,h2⟩ := mem_filter.mp hx
      exact ⟨box (hs X h1).1 c,h2⟩)
    rwa [card_image_of_injective _ (injective (preserves c))] at h
  calc
    _ ≤ ∑ c : Choice, ((U c).card:ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _c : Choice, C * (4*r)^(a+ε) := sum_le_sum fun c _ => hb c
    _ = _ := by
      have h0 := zero_lt_one.trans_le hr
      rw [sum_const,nsmul_eq_mul,card_univ,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) h0.le]
      norm_num [Choice]
      ring

theorem defect_bound : BoxCount (fun X => RankLe 1 X ∧ Diagonal X) 10 := by
  intro ε hε
  obtain ⟨C,hC,hb⟩ := Pencil.defect_count hε
  refine ⟨C,hC,?_⟩
  intro r hr S hs
  have h := hb r hr (S.image rows) (by
    intro y hy
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,h₁,ha⟩ := hs X hX
    exact ⟨bounded_block hx 0,bounded_block hx 1,bounded_block hx 2,bounded_block hx 3,
        has_defect X h₁ ha⟩)
  rwa [card_image_of_injective _ rows_inj] at h

/-- An isotropic row is a singular 2-by-2 matrix. Four independent
such rows already suffice here, even when the entire shift is zero. -/
theorem isotropic_count : BoxCount Isotropic 8 := by
  intro ε hε
  obtain ⟨K,hK,hk⟩ := Pencil.rank_one (by linarith : 0 < ε/4)
  refine ⟨K^4,by positivity,?_⟩
  intro r hr S hs
  have h0 : 0 < r := zero_lt_one.trans_le hr
  let U (i : Fin 4) := S.image fun X => block X i
  have hb (i : Fin 4) : ((U i).card:ℝ) ≤ K * r^(ε/4) * r^2 := by
    refine hk r r hr hr (by nlinarith) (U i) ?_
    intro y hy
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,ha⟩ := hs X hX
    refine ⟨bounded_block hx i,?_⟩
    have hd := (det_block X i).trans (ha i)
    exact (mul_eq_zero.mp hd).resolve_left (by norm_num)
  let T := U 0 ×ˢ U 1 ×ˢ U 2 ×ˢ U 3
  have hmem : ∀ X ∈ S, rows X ∈ T := by
    intro X hx
    simp only [T,rows,mem_product]
    exact ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx,mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  calc
    _ ≤ (T.card:ℝ) := Nat.cast_le.mpr (card_le_card_of_injOn rows hmem rows_inj.injOn)
    _ ≤ (K * r^(ε/4) * r^2)^4 := by
      simp only [T,card_product,Nat.cast_mul]
      have h1 := hb 0
      have h2 := hb 1
      have h3 := hb 2
      have h4 := hb 3
      generalize K * r^(ε/4) * r^2 = A at *
      rw [show A^4 = A*(A*(A*A)) by ring]
      have ha := (Nat.cast_nonneg _).trans h1
      gcongr
    _ = K^4 * r^(8+ε) := by
      rw [mul_pow,mul_pow,←Real.rpow_mul_natCast h0.le (ε/4),Real.rpow_add h0 (8:ℝ) ε]
      rw [show ε/4 * (↑(4:ℕ) : ℝ) = ε by push_cast; ring]
      norm_num
      ring

end TwoMarked.Incidence.Gram
