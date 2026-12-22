import IncidenceGramSelectCount

/-! # From nondegenerate first rows to arbitrary rank-two shifted Gram matrices

The changes of rows are integral isometries of the split form. There are
only eighteen choices, independent of the box and the shift parameter.
The entirely isotropic case needs no pivot. -/

noncomputable section
namespace TwoMarked.Incidence.Gram

theorem rank_one_count : BoxCount (RankLe 1) 10 := by
  refine BoxCount.include_subset (BoxCount.union (BoxCount.increase isotropic_count
    (by norm_num : (8:ℝ) ≤ 10)) (BoxCount.pull defect_bound)) ?_
  intro X hx
  by_cases he : Isotropic X
  · exact Or.inl he
  obtain ⟨c,hc⟩ := choice_diag X he
  exact Or.inr ⟨c,hx.change (preserves c),hc⟩

theorem rank_two_count (h : BoxCount (fun X => RankLe 2 X ∧ Nice X) 13) :
    BoxCount (RankLe 2) 13 := by
  refine BoxCount.include_subset (BoxCount.union (BoxCount.increase rank_one_count
    (by norm_num : (10:ℝ) ≤ 13)) (BoxCount.pull h)) ?_
  intro X hx
  obtain ⟨l,hl,hr⟩ := hx
  by_cases h1 : (shift X l).rank ≤ 1
  · exact Or.inl ⟨l,hl,h1⟩
  obtain ⟨c,hc⟩ := select_two X (l:=l) (by omega)
  exact Or.inr ⟨c,RankLe.change ⟨l,hl,hr⟩ (preserves c),hc⟩

end TwoMarked.Incidence.Gram
