import IncidenceAlgebra
import IncidenceHeight
import IncidenceWitness

/-!
# Reciprocal coordinates in the actual finite-field flag lattice
-/

namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.Incidence.Algebra
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]

abbrev Pt (p : ℕ) := Option (ZMod p)
def det (a b : Pt p) : ZMod p := (line a 0 : ZMod p)*line b 1 - (line a 1 : ZMod p)*line b 0

theorem det_eq_zero (a b : Pt p) : det a b = 0 ↔ a = b := by
  cases a <;> cases b <;> simp [det,line,sub_eq_zero,eq_comm]

structure Ratio (a b c : Pt p) where
  s : ZMod p
  u : ZMod p
  unit : u ≠ 0
  vanishes : s = 0 ↔ b = c
  step : ∀ i, (line c i : ZMod p) = u * (s * line a i + line b i)

def ratio {a b c : Pt p} (hab : a ≠ b) (hac : a ≠ c) : Ratio a b c where
  s := det c b / det a c
  u := det a c / det a b
  unit := div_ne_zero (mt (det_eq_zero _ _).mp hac) (mt (det_eq_zero _ _).mp hab)
  vanishes := by
    rw [div_eq_zero_iff,det_eq_zero,det_eq_zero]
    simp [hac,eq_comm]
  step := by
    intro i
    have hac' := mt (det_eq_zero _ _).mp hac
    have hab' := mt (det_eq_zero _ _).mp hab
    field_simp
    fin_cases i <;> simp [det] <;> ring

def value (B : Tensor) (x : Flag p) : ZMod p := (eval B (lift x) : ZMod p)

theorem value_zero (B : Tensor) (x : Flag p) : value B x = 0 ↔ zeroFlag B x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _

theorem vanishes {B : Tensor} {x : Flag p} (h : B ∈ A x) :
    value B x = 0 ∧ ∀ i c, value B (update x i c) = 0 := by
  simp only [value_zero]
  exact (mem_filter.mp ((singular_iff B x).mp h)).2

theorem expand {a b c : Pt p} (R : Ratio a b c) (B : Tensor) (x : Flag p) (i : Fin 4) :
    value B (update x i c) =
      R.u * (R.s * value B (update x i a) + value B (update x i b)) := by
  unfold value
  rw [lift_update,lift_update,lift_update,eval_update B (lift x) i (line c),
    eval_update B (lift x) i (line a),eval_update B (lift x) i (line b)]
  push_cast
  rw [R.step, R.step]
  ring

/-- If the restriction to a fixed line vanishes identically, its direction
cannot belong to any balanced flag for a nonzero small tensor. -/
theorem live {x : Flag p} (hx : Balanced x) (i : Fin 4) {r : ℝ}
    {B : Tensor} (hb : ∀ j, |(B j : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0) :
    ∃ y : Flag p, value B (update y i (x i)) ≠ 0 := by
  by_contra! hd
  apply hn
  apply no_dead_direction x hx i B hb hr
  intro u
  have he := (value_zero B _).mp (hd (vertex u))
  unfold zeroFlag at he
  rw [lift_update,eval_update] at he
  have hv (a : Fin 2) :
      eval B (update (lift (vertex u : Flag p)) i (if a = 0 then ![1,0] else ![0,1])) =
        B (index (update u i a)) := by
    rw [← eval_vertex (p := p) B (update u i a)]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      fin_cases a <;> simp [vertex,lift]
    · simp [h,vertex,lift]
  rw [show eval B (update (lift (vertex u : Flag p)) i ![1,0]) = _ from hv 0,
    show eval B (update (lift (vertex u : Flag p)) i ![0,1]) = _ from hv 1] at he
  exact he

theorem interpolate {B : Tensor} {x y z : Flag p} {D : Finset (Fin 4)}
    (hne : ∀ i ∈ D, x i ≠ y i)
    (h : ∀ t : Flag p, (∀ i ∈ D, t i = x i ∨ t i = y i) →
      (∀ i ∉ D, t i = z i) → value B t = 0) : value B z = 0 := by
  induction D using Finset.induction_on generalizing z with
  | empty => exact h z (by simp) (by simp)
  | @insert i D hi ih =>
    have hne' : ∀ j ∈ D, x j ≠ y j := fun j hj => hne _ (mem_insert_of_mem hj)
    have step (a : Pt p) (ha : a = x i ∨ a = y i) : zeroFlag B (update z i a) := by
      apply (value_zero _ _).mp
      apply ih hne'
      intro t ht ht'
      apply h t
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj'
        · rw [ht' _ hi, update_self]
          exact ha
        exact ht _ hj'
      intro j hj
      simp only [mem_insert,not_or] at hj
      rw [ht' _ hj.2,update_of_ne hj.1]
    apply (value_zero _ _).mpr
    have hline := chart_two B z i (x i) (y i) (hne _ (mem_insert_self _ _))
      (step _ (.inl rfl)) (step _ (.inr rfl)) (z i)
    rwa [update_eq_self] at hline

/-- All eight adapted corners cannot vanish on a balanced slice. -/
theorem active_corner {B : Tensor} {x y : Flag p} (hx : Balanced x)
    (i : Fin 4) (hne : ∀ j, j ≠ i → x j ≠ y j) {r : ℝ}
    (hb : ∀ j, |(B j : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0) :
    ∃ t : Flag p, (∀ j, t j = x j ∨ t j = y j) ∧ t i = x i ∧ value B t ≠ 0 := by
  obtain ⟨z,hz⟩ := live hx i hb hr hn
  by_contra! h
  apply hz
  apply interpolate (D := univ.erase i) (x := x) (y := y) (fun j hj => hne j (mem_erase.mp hj).1)
  intro t ht ht'
  have ti : t i = x i := by rw [ht' _ (notMem_erase _ _),update_self]
  apply h t _ ti
  intro j
  by_cases hj : j = i
  · subst j; exact .inl ti
  exact ht j (mem_erase.mpr ⟨hj,mem_univ _⟩)

/-- Two singular flags differing in exactly three coordinates force
a dead direction in their common slot. -/
theorem forbid_three {B : Tensor} {x y : Flag p} (hx : Balanced x)
    (hX : B ∈ A x) (hY : B ∈ A y) (i : Fin 4)
    (he : x i = y i) (hne : ∀ j, j ≠ i → x j ≠ y j) {r : ℝ}
    (hb : ∀ j, |(B j : ℝ)| ≤ r) (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2)
    (hn : B ≠ 0) : False := by
  obtain ⟨t,ht,hti,htn⟩ := active_corner hx i hne hb hr hn
  have lower (u : Flag p) (hu : B ∈ A u) : 2 ≤ (slots u t).card := by
    by_contra! hh
    have hh' := card_le_one.mp (show (slots u t).card ≤ 1 by omega)
    by_cases hu' : u = t
    · subst u
      exact htn (vanishes hu).1
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hu'
    have eq : t = update u j (t j) := by
      funext k
      by_cases hk : k = j
      · subst k; simp
      rw [update_of_ne hk]
      by_contra hk'
      exact hk (hh' k (mem_filter.mpr ⟨mem_univ _,Ne.symm hk'⟩) j
        (mem_filter.mpr ⟨mem_univ _,hj⟩))
    apply htn
    rw [eq]
    exact (vanishes hu).2 _ _
  have hd : Disjoint (slots x t) (slots y t) := by
    rw [disjoint_left]
    intro j h₁ h₂
    rcases ht j with hj|hj
    · exact (mem_filter.mp h₁).2 hj.symm
    exact (mem_filter.mp h₂).2 hj.symm
  have hsub : slots x t ∪ slots y t ⊆ univ.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    rcases mem_union.mp hj with m|m
    · exact (mem_filter.mp m).2 hti.symm
    exact (mem_filter.mp m).2 (he.symm.trans hti.symm)
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hd,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hh
  have hl := lower x hX
  have hr' := lower y hY
  omega

end
end TwoMarked.Incidence.Chart
