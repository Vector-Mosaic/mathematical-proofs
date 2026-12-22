import BidegreeHigh

/-!
# The balanced bidegree projection estimate

This file combines the rank-zero, rank-two and rank-three counts
with finite character orthogonality. The result holds uniformly in
the centre of each box and for arbitrary integral affine lifts
of distinct balanced flags.
-/

namespace TwoMarked.Bidegree

open Finset
open scoped Classical

def dualConstant : ℕ := 1 + 3135283200 + highConstant

variable {α : Type} {p : ℕ} {X Y : α → ℤ}

lemma short_count (hp : p.Prime) (S : Finset (α × Form)) (hi : FlagInj p X Y S)
    (hS : ∀ t ∈ S, Balanced p (X t.1) ∧ Balanced p (Y t.1) ∧
      t.2 ∈ shortDual p (X t.1) (Y t.1) (dualRadius p)) :
    S.card ≤ dualConstant * p^2 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let Q (t : α × Form) := t.2 = 0
  let U := S.filter fun t => ¬ Q t
  let D (t : α × Form) := Low (mat t.2)
  have h₀ : (S.filter Q).card ≤ p^2 := by
    have h₁ : (S.filter Q).card ≤ (S.image Prod.fst).card := by
      apply card_le_card_of_injOn Prod.fst (fun t ht => mem_image_of_mem _ (mem_filter.mp ht).1)
      intro t ht u hu he
      exact Prod.ext he ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
    have h₂ := card_le_card_of_injOn (t:=univ) _ (fun _ _ => mem_univ _) hi
    simpa [ZMod.card,pow_two] using h₁.trans h₂
  have hU (t : α × Form) (ht : t ∈ U) : Valid p (dualRadius p) X Y t := by
    obtain ⟨h,hne⟩ := mem_filter.mp ht
    obtain ⟨hx,hy,hz⟩ := hS t h
    exact ⟨hx,hy,hz,hne⟩
  have hu := flag_subset hi (show U ⊆ S from filter_subset _ _)
  have hlow : (U.filter D).card ≤ 3135283200*p^2 := by
    apply rank_two_global hp le_rfl _ (flag_subset hu (filter_subset _ _))
    intro t ht
    exact ⟨hU t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have hhigh : (U.filter fun t => ¬ D t).card ≤ highConstant*p^2 := by
    apply rank_three_global hp _ (flag_subset hu (filter_subset _ _))
    intro t ht
    exact ⟨hU t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  rw [← card_filter_add_card_filter_not Q]
  change (S.filter Q).card + U.card ≤ _
  rw [← card_filter_add_card_filter_not (s:=U) D]
  exact (Nat.add_le_add h₀ (Nat.add_le_add hlow hhigh)).trans
    (le_of_eq (by unfold dualConstant; ring))

lemma pairwise_fibres (P : Finset α) (A : α → Finset Form) :
    ∃ S : Finset (α × Form), (∀ t ∈ S, t.1 ∈ P ∧ t.2 ∈ A t.1) ∧
      S.card = ∑ i ∈ P, (A i).card := by
  let F (i : α) := (A i).image (fun z => (i,z))
  refine ⟨P.biUnion F,?_,?_⟩
  · intro t ht
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨hi,hz⟩
  · have hdis : (↑P : Set α).PairwiseDisjoint F := by
      intro i _ j _ hne
      rw [Function.onFun,disjoint_left]
      intro t ht ht'
      obtain ⟨z,_,rfl⟩ := mem_image.mp ht
      obtain ⟨v,_,he⟩ := mem_image.mp ht'
      exact hne (congrArg Prod.fst he.symm)
    rw [card_biUnion hdis]
    exact sum_congr rfl fun i _ => card_image_of_injective _ fun _ _ h => congrArg Prod.snd h

theorem dual_estimate {p : ℕ} (hp : p.Prime) {α : Type} (P : Finset α) (x y : α → ℤ)
    (hi : Set.InjOn (fun i => ((x i : ZMod p),(y i : ZMod p))) ↑P)
    (hb : ∀ i ∈ P, Balanced p (x i) ∧ Balanced p (y i)) :
    ∑ i ∈ P, (shortDual p (x i) (y i) (dualRadius p)).card ≤ dualConstant * p^2 := by
  obtain ⟨S,hS,he⟩ := pairwise_fibres P (fun i => shortDual p (x i) (y i) (dualRadius p))
  rw [←he]
  apply short_count (X:=x) (Y:=y) hp S
  · apply Set.InjOn.mono _ hi
    intro i h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    exact (hS t ht).1
  · intro t ht
    obtain ⟨h,hz⟩ := hS t ht
    exact ⟨(hb _ h).1,(hb _ h).2,hz⟩

theorem balanced_projection_bound (hp : p.Prime) (P : Finset α) (x y : α → ℤ)
    (hi : Set.InjOn (fun i => ((x i : ZMod p),(y i : ZMod p))) ↑P)
    (hb : ∀ i ∈ P, Balanced p (x i) ∧ Balanced p (y i))
    (U : ℕ) (a : α → Form) (A : α → Finset Form)
    (ha : ∀ j ∈ P, ∀ f ∈ A j, (∀ i, |f i - a j i| ≤ (U:ℤ)) ∧ jet p (x j) (y j) f) :
    (∑ j ∈ P, (A j).card) * p^2 ≤ dualConstant * (4 * 4000^9) * (U^9 + p^4 * p.sqrt) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  exact projection_bound P x y hp.two_le U a A ha dualConstant (dual_estimate hp P x y hi hb)

end TwoMarked.Bidegree

#print axioms TwoMarked.Bidegree.dual_estimate
#print axioms TwoMarked.Bidegree.balanced_projection_bound
