import IncidenceGramCountSlices

/-! # The three unrestricted rows and the conic bound -/

noncomputable section
namespace TwoMarked.Incidence.Gram

open Finset
open scoped Classical

def rowBox (R : ℕ) : Finset Row := Fintype.piFinset fun _ => interval R

def firstThree (X : IMat) := (X 0, X 1, X 2)

def tripleBox (R : ℕ) := (rowBox R) ×ˢ (rowBox R) ×ˢ (rowBox R)

theorem rowBox_mem {u : Row} {R : ℕ} : u ∈ rowBox R ↔ Schur.Bounded R u := by
  simp [rowBox,Fintype.mem_piFinset,interval_mem,Schur.Bounded]

theorem tripleBox_card (R : ℕ) : (tripleBox R).card = (2*R+1)^12 := by
  have h : (rowBox R).card = (2*R+1)^4 := by
    simp [rowBox,Fintype.card_piFinset,interval_card]
  rw [tripleBox,card_product,card_product,h]
  ring

variable {R : ℕ} {L : ℝ}

theorem fixed_rows (hR : 1 ≤ R) (hc : ConicCost (Schur.weight R) L) (hL : 0 < L)
    (S : Finset IMat) (t : Row × Row × Row)
    (hs : ∀ X ∈ S, (∀ i, Schur.Bounded R (X i)) ∧ RankLe 2 X ∧ Nice X ∧ firstThree X = t) :
    (S.card:ℝ) ≤ 2*((4+L)*(2*(R:ℝ)+1)) := by
  by_cases hn : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨B,hB⟩ := hn
  obtain ⟨hb,_,⟨ha,hd⟩,rfl⟩ := hs B hB
  have hi : Set.InjOn (fun X : IMat => X 3) ↑S := by
    intro X hX Y hY he
    have h := (hs X hX).2.2.2.trans (hs Y hY).2.2.2.symm
    simp only [firstThree, Prod.mk.injEq] at h
    ext i j
    fin_cases i
    · exact congrFun h.1 j
    · exact congrFun h.2.1 j
    · exact congrFun h.2.2 j
    · exact congrFun he j
  rw [← card_image_of_injOn hi]
  apply Schur.last_bound hR (hb 0) (hb 1) (hb 2) ha hd hc hL
  intro x hx
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
  obtain ⟨hx,hr,hn,he⟩ := hs X hX
  refine ⟨hx 3, ?_⟩
  simp only [firstThree,Prod.mk.injEq] at he
  rw [← he.1,← he.2.1,← he.2.2]
  exact Schur.reduce hn hr

theorem integral_count (hR : 1 ≤ R) (hc : ConicCost (Schur.weight R) L) (hL : 0 < L)
    (S : Finset IMat)
    (hs : ∀ X ∈ S, (∀ i, Schur.Bounded R (X i)) ∧ RankLe 2 X ∧ Nice X) :
    (S.card:ℝ) ≤ 2*(4+L)*(2*(R:ℝ)+1)^13 := by
  have hm : Set.MapsTo firstThree ↑S ↑(tripleBox R) := by
    intro X hX
    have hb := (hs X hX).1
    exact mem_product.mpr ⟨rowBox_mem.mpr (hb 0),mem_product.mpr
      ⟨rowBox_mem.mpr (hb 1),rowBox_mem.mpr (hb 2)⟩⟩
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ tripleBox R,2*((4+L)*(2*(R:ℝ)+1)) := by
      apply sum_le_sum
      intro t _
      apply fixed_rows hR hc hL _ t
      intro X hX
      obtain ⟨hX,he⟩ := mem_filter.mp hX
      exact ⟨(hs X hX).1,(hs X hX).2.1,(hs X hX).2.2,he⟩
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,tripleBox_card]
      push_cast
      ring

end TwoMarked.Incidence.Gram
#print axioms TwoMarked.Incidence.Gram.integral_count

