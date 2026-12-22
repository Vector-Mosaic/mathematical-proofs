import IncidencePlane

/-!
# Finite configurations with a common pair of slots
-/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.Incidence.Algebra
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {x y z w : Flag p}

theorem varies {y z : Flag p} (hy : B ∈ A y)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : z i = y i) (hj : z j = y j) (hk : z k = y k) :
    value B z = 0 := by
  apply near hy z (T := {i,j,k}) (by simp [hij,hik,hjk])
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl|rfl <;> assumption

/-- If two singular points differ in two slots, the restriction to the
two common lines is identically zero. Only interpolation in the first
slot is necessary. -/
theorem fixed (hy : B ∈ A y) (hz : B ∈ A z)
    {i k l : Fin 4} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l)
    (hi : y i ≠ z i) (hk : y k = z k) (hl : y l = z l)
    (t : Flag p) (ht : t k = y k) (ht' : t l = y l) :
    value B t = 0 := by
  apply (value_zero _ _).mpr
  rw [← update_eq_self i t]
  apply chart_two B t i _ _ hi
  · apply (value_zero _ _).mp
    exact varies hy hik hil hkl (update_self ..)
      (by rw [update_of_ne hik.symm,ht]) (by rw [update_of_ne hil.symm,ht'])
  apply (value_zero _ _).mp
  exact varies hz hik hil hkl (update_self ..)
    (by rw [update_of_ne hik.symm,ht,hk]) (by rw [update_of_ne hil.symm,ht',hl])

/-- For three points as above the two transverse bilinears vanish on all
three projections. This covers both the two-slot and the four-slot charts. -/
theorem projected (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z) (ha : Balanced y)
    {r : ℝ} (hb : ∀ n, |(B n : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    {i j k l : Fin 4} (hd : distinct i j k l)
    (hi : y i ≠ z i) (hk : y k = z k) (hl : y l = z l)
    (hxi : x i ≠ y i) (hxj : x j ≠ y j)
    (t : Flag p) (ti : t i = x i) (tj : t j = x j) (tl : t l = y l) :
    value B t = 0 := by
  by_cases hh : y k = x k
  · have he : y l = x l := by
      by_contra h
      apply forbid_three ha hy hx k hh _ hb hr hn
      intro m hm
      have ht := mem_erase.mpr (show m ≠ k ∧ m ∈ univ from ⟨hm,mem_univ _⟩)
      rw [erase_three (show distinct k i j l by unfold distinct at *; tauto)] at ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> tauto
    exact varies hx hd.1 hd.2.2.1 hd.2.2.2.2.1 ti tj (tl.trans he)
  apply (value_zero _ _).mpr
  rw [← update_eq_self k t]
  apply chart_two B t k _ _ hh
  · apply (value_zero _ _).mp
    exact fixed hy hz hd.2.1 hd.2.2.1 hd.2.2.2.2.2 hi hk hl _
      (update_self ..) (by rw [update_of_ne hd.2.2.2.2.2.symm,tl])
  apply (value_zero _ _).mp
  exact varies hx hd.1 hd.2.1 hd.2.2.2.1
    (by rw [update_of_ne hd.2.1,ti]) (by rw [update_of_ne hd.2.2.2.1,tj]) (update_self ..)

end
end TwoMarked.Incidence.Chart
