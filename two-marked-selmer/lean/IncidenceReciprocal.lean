import IncidenceChart

/-!
# Deriving the complementary pair matrix from actual singular flags

The interpolation is by subsets in arbitrary slot order. After fixing
one slot at the first vertex, only the terms with exactly one further
copy of that vertex survive.
-/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.Incidence.Algebra
open scoped Classical
noncomputable section

variable {p : ℕ}

def mix (x y : Flag p) (S : Finset (Fin 4)) : Flag p := fun i => if i ∈ S then x i else y i

theorem mix_empty (x y : Flag p) : mix x y ∅ = y := by
  funext i; simp [mix]

theorem mix_insert (x y : Flag p) (S : Finset (Fin 4)) (i : Fin 4) :
    mix x y (insert i S) = update (mix x y S) i (x i) := by
  funext j
  by_cases e : j = i
  · subst j; simp [mix]
  simp [mix,e]

variable [Fact p.Prime] {B : Tensor} {x y z : Flag p}

theorem near (hx : B ∈ A x) (t : Flag p) {T : Finset (Fin 4)} (ht : 3 ≤ T.card)
    (h : ∀ i ∈ T, t i = x i) : value B t = 0 := by
  by_cases he : x = t
  · subst t; exact (vanishes hx).1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have hc : (Tᶜ).card ≤ 1 := by
    rw [card_compl,Fintype.card_fin]
    omega
  have h' : t = update x i (t i) := by
    funext j
    by_cases hji : j = i
    · subst j; simp
    rw [update_of_ne hji]
    by_contra hj
    exact hji (card_le_one.mp hc j (mem_compl.mpr (fun m => hj (h _ m)))
      i (mem_compl.mpr (fun m => hi (h _ m).symm)))
  rw [h']
  exact (vanishes hx).2 _ _

def term (B : Tensor) (x y z : Flag p) (T S : Finset (Fin 4)) : ZMod p :=
  value B (mix z (mix x y T) S)

theorem term_step (R : ∀ i, Ratio (x i) (y i) (z i)) (B : Tensor)
    {S T : Finset (Fin 4)} {i : Fin 4} (hi : i ∉ S) (hit : i ∉ T) :
    term B x y z T (insert i S) =
    (R i).u * ((R i).s * term B x y z (insert i T) S + term B x y z T S) := by
  have h₁ : update (mix z (mix x y T) S) i (x i) = mix z (mix x y (insert i T)) S := by
    funext j
    by_cases e : j = i
    · subst j; simp [mix,hi]
    simp [mix,e]
  have h₂ : update (mix z (mix x y T) S) i (y i) = mix z (mix x y T) S := by
    convert update_eq_self i (mix z (mix x y T) S) using 2
    simp [mix,hi,hit]
  unfold term
  rw [mix_insert,expand (R i),h₁,h₂]

theorem two (hx : B ∈ A x) (R : ∀ i, Ratio (x i) (y i) (z i))
    {S T : Finset (Fin 4)} (ht : T.card = 2) (hd : Disjoint S T) :
    term B x y z T S = (∏ j ∈ S, (R j).u) * value B (mix x y T) := by
  induction S using Finset.induction_on with
  | empty => simp [term,mix_empty]
  | @insert i S hi ih =>
    obtain ⟨hit,hd'⟩ := disjoint_insert_left.mp hd
    have hh : term B x y z (insert i T) S = 0 := by
      apply near hx _ (T := insert i T) (by rw [card_insert_of_notMem hit,ht])
      intro j hj
      have hne : j ∉ S := disjoint_right.mp (disjoint_insert_right.mpr ⟨hi,hd'⟩) hj
      simp [mix,hne,hj]
    rw [term_step R _ hi hit,hh,ih hd',prod_insert hi]
    ring

theorem one (hx : B ∈ A x) (hy : B ∈ A y) (R : ∀ i, Ratio (x i) (y i) (z i))
    {S : Finset (Fin 4)} {i : Fin 4} (hi : i ∉ S) :
    term B x y z {i} S =
      (∏ j ∈ S, (R j).u) * ∑ j ∈ S, (R j).s * value B (mix x y {j,i}) := by
  induction S using Finset.induction_on with
  | empty =>
    have h : mix x y {i} = update y i (x i) := by
      rw [← insert_empty_eq, mix_insert,mix_empty]
    simp [term,mix_empty,h,(vanishes hy).2]
  | @insert j S hj ih =>
    simp only [mem_insert,not_or] at hi
    have hji : j ∉ ({i} : Finset (Fin 4)) := by simp [Ne.symm hi.1]
    have hd : Disjoint S ({j,i} : Finset (Fin 4)) :=
      disjoint_insert_right.mpr ⟨hj,disjoint_singleton_right.mpr hi.2⟩
    rw [term_step R _ hj hji,two hx R (by simp [Ne.symm hi.1]) hd,ih hi.2,
      prod_insert hj,sum_insert hj]
    ring

theorem reciprocal (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (R : ∀ i, Ratio (x i) (y i) (z i)) (i : Fin 4) :
    ∑ j ∈ univ.erase i, (R j).s * value B (mix x y {j,i}) = 0 := by
  have he : mix z (mix x y {i}) (univ.erase i) = update z i (x i) := by
    funext j
    by_cases e : j = i
    · subst j; simp [mix]
    simp [mix,e]
  have ht := one hx hy R (notMem_erase i univ)
  unfold term at ht
  rw [he,(vanishes hz).2] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (prod_ne_zero_iff.mpr fun j _ => (R j).unit)

def edge (B : Tensor) (x y : Flag p) (i j : Fin 4) : ZMod p :=
  value B (mix x y {j,i})

theorem edge_comm (B : Tensor) (x y : Flag p) (i j : Fin 4) :
    edge B x y i j = edge B x y j i := by
  rw [edge,edge,pair_comm]

def distinct (i j k l : Fin 4) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

theorem erase_three {i j k l : Fin 4} (hd : distinct i j k l) :
    univ.erase i = {j,k,l} := by
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd
  symm
  apply eq_of_subset_of_card_le
  · simp [Finset.subset_iff,hij.symm,hik.symm,hil.symm]
  simp [hjk,hjl,hkl]

theorem row (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (R : ∀ i, Ratio (x i) (y i) (z i))
    {i j k l : Fin 4} (hd : distinct i j k l) :
    edge B x y i j * (R j).s + edge B x y i k * (R k).s +
      edge B x y i l * (R l).s = 0 := by
  have h := reciprocal hx hy hz R i
  rw [erase_three hd] at h
  obtain ⟨_,_,_,hjk,hjl,hkl⟩ := hd
  simp only [sum_insert (show j ∉ ({k,l} : Finset (Fin 4)) by simp [hjk,hjl]),
    sum_insert (show k ∉ ({l} : Finset (Fin 4)) by simp [hkl]),sum_singleton] at h
  unfold edge
  linear_combination h

theorem kernel (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (R : ∀ i, Ratio (x i) (y i) (z i))
    {i j k l : Fin 4} (hd : distinct i j k l) :
    ker (edge B x y i j) (edge B x y k l) (edge B x y i k)
      (edge B x y i l) (edge B x y j k) (edge B x y j l)
      (R i).s (R j).s (R k).s (R l).s := by
  refine ⟨row hx hy hz R hd,?_,?_,?_⟩
  · rw [edge_comm B x y i j]
    exact row hx hy hz R (by unfold distinct at *; tauto)
  · rw [edge_comm B x y i k,edge_comm B x y j k]
    exact row hx hy hz R (by unfold distinct at *; tauto)
  · rw [edge_comm B x y i l,edge_comm B x y j l,edge_comm B x y k l]
    exact row hx hy hz R (by unfold distinct at *; tauto)

end
end TwoMarked.Incidence.Chart

#print axioms TwoMarked.Incidence.Chart.reciprocal
