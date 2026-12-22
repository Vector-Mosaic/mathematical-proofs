import IncidenceCross
import IncidencePencil
import IncidenceSurface

/-! # The reduced supports for the incidence bound -/
namespace TwoMarked.Incidence.Chart
open Finset TwoMarked.Flags TwoMarked.Transference
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def ruling (B : Tensor) (y z : Flag p) : Prop :=
  ∃ i, y i ≠ z i ∧ ∀ t : Flag p,
    (2 ≤ (univ.filter (fun j => j ≠ i ∧ t j = y j)).card) → value B t = 0

def pairCase (B : Tensor) (y : Flag p) : Prop :=
  ∃ i j k l, distinct i j k l ∧
    (∀ t : Flag p, t k = y k → t l = y l → value B t = 0) ∧
    ∀ u v : Flag p, u l = y l → v k = y k →
    ∀ a b c d : Pt p,
      cell B i j u a b * cell B i j v c d = cell B i j v a b * cell B i j u c d

def nonzeroShift (B : Tensor) (x y : Flag p) : Prop :=
  ∃ i j k l, distinct i j k l ∧ edge B x y i j * edge B x y k l ≠ 0

def fullCase (B : Tensor) (x y : Flag p) : Prop :=
  (∀ i, x i ≠ y i) ∧ (∃ z, B ∈ A z ∧ (∀ i, x i ≠ z i) ∧ (∀ i, y i ≠ z i)) ∧
    nonzeroShift B x y ∧ ∀ i j k l, distinct i j k l →
    4*edge B x y i k*edge B x y i l*edge B x y j k*edge B x y j l =
      (edge B x y i j * edge B x y k l -
       edge B x y i k * edge B x y j l - edge B x y i l * edge B x y j k)^2

def alternatives (B : Tensor) (X : Finset (Flag p)) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, ∃ z ∈ X, B ∈ A x ∧ B ∈ A y ∧ B ∈ A z ∧
    (ruling B y z ∨ pairCase B y ∨ fullCase B x y)

variable {B : Tensor} {x y z : Flag p}

theorem ruling_of_one (hy : B ∈ A y) (hz : B ∈ A z)
    {i : Fin 4} (hi : y i ≠ z i) (he : ∀ k, k ≠ i → y k = z k) :
    ruling B y z := by
  refine ⟨i,hi,?_⟩
  intro t h
  obtain ⟨j,hj,l,hl,hjl⟩ := one_lt_card.mp h
  obtain ⟨hji,hjt⟩ := (mem_filter.mp hj).2
  obtain ⟨hli,hlt⟩ := (mem_filter.mp hl).2
  exact fixed hy hz hji.symm hli.symm hjl hi (he _ hji) (he _ hli) _ hjt hlt

theorem nonzero_shift (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (ha : Balanced x) (h₂ : (2:ZMod p) ≠ 0)
    {r : ℝ} (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    (ho : ∀ i, x i ≠ y i) (ho' : ∀ i, x i ≠ z i) (ho'' : ∀ i, y i ≠ z i) :
    nonzeroShift B x y := by
  let i : Fin 4 := 0
  obtain ⟨j,hji,hj⟩ := active_edge hx hy ha ho hb hr hn i
  have hh : ((univ.erase i).erase j).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hji,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  obtain ⟨k,l,hkl,he⟩ := card_eq_two.mp hh
  have hk : k ∈ (univ.erase i).erase j := by simp [he]
  have hl : l ∈ (univ.erase i).erase j := by simp [he]
  simp only [mem_erase,mem_univ,and_true] at hk hl
  have hd : distinct i j k l := by unfold distinct; tauto
  let R := fun m => ratio (ho m) (ho' m)
  have h := (Algebra.scaled_edges h₂ (kernel hx hy hz R hd)).1
  refine ⟨i,j,k,l,hd,mul_ne_zero hj ?_⟩
  intro h₀
  rw [h₀,zero_mul,zero_mul] at h
  exact mul_ne_zero (mul_ne_zero hj (mt (R i).vanishes.mp (ho'' i)))
    (mt (R j).vanishes.mp (ho'' j)) h

theorem alternatives_of_line (X : Finset (Flag p)) (ha : ∀ t ∈ X, Balanced t)
    (h₂ : (2:ZMod p) ≠ 0) {r : ℝ} (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    (h : lineWitness (X.filter fun x => B ∈ A x)) :
    alternatives B X := by
  obtain ⟨x,hx,y,hy,z,hz,hs,hn'⟩ := h
  obtain ⟨h₁,hx⟩ := mem_filter.mp hx
  obtain ⟨h₂',hy⟩ := mem_filter.mp hy
  obtain ⟨h₃,hz⟩ := mem_filter.mp hz
  refine ⟨x,h₁,y,h₂',z,h₃,hx,hy,hz,?_⟩
  have hxi (i : Fin 4) (hi : y i ≠ z i) : x i ≠ y i :=
    fun he => hi (he.symm.trans ((slots_eq _ _ _ hs i).mp he))
  have hxz (i : Fin 4) (hi : y i ≠ z i) : x i ≠ z i :=
    mt (slots_eq _ _ _ hs i).mpr (hxi i hi)
  by_cases hag : ∃ k, y k = z k
  · obtain ⟨k,hk⟩ := hag
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn'
    obtain ⟨l,j,hd,hl⟩ := order hy hz (ha y h₂') hb hr hn hk hi
    have hd' : distinct i j k l := by unfold distinct at *; tauto
    by_cases hj : y j = z j
    · left
      apply ruling_of_one hy hz hi
      intro m hm
      have he := mem_erase.mpr (show m ≠ i ∧ m ∈ univ from ⟨hm,mem_univ _⟩)
      rw [erase_three hd'] at he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> assumption
    right; left
    exact ⟨i,j,k,l,hd',fixed hy hz hd'.2.1 hd'.2.2.1 hd'.2.2.2.2.2 hi hk hl,
      transverse_rows hx hy hz (ha y h₂') hb hr hn hd' hi hj hk hl
        (hxi _ hi) (hxi _ hj) (hxz _ hj)⟩
  push Not at hag
  have hxy := fun i => hxi i (hag i)
  right; right
  exact ⟨hxy,⟨z,hz,fun i => hxz i (hag i),hag⟩,nonzero_shift hx hy hz (ha x h₁) h₂ hb hr hn hxy (fun i => hxz i (hag i)) hag,
    fun _ _ _ _ hd =>
    opposite_line hx hy hz h₂ hxy (fun i => hxz i (hag i)) hag hd⟩

end
end TwoMarked.Incidence.Chart
#print axioms TwoMarked.Incidence.Chart.alternatives_of_line
