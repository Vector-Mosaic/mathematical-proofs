import IncidenceReciprocal

/-!
# Balanced flags in a single reciprocal chart meeting the opposite vertex
-/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.Incidence.Algebra
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {x y z w : Flag p}

theorem active_edge (hx : B ∈ A x) (hy : B ∈ A y) (ha : Balanced x)
    (ho : ∀ i, x i ≠ y i) {r : ℝ} (hb : ∀ j, |(B j : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0) (i : Fin 4) :
    ∃ j, j ≠ i ∧ edge B x y i j ≠ 0 := by
  obtain ⟨t,ht,hti,htn⟩ := active_corner ha i (fun j _ => ho j) hb hr hn
  let S := univ.filter (fun j => t j = x j)
  have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,hti⟩
  have hc : S.card ≤ 2 := by
    by_contra! h
    exact htn (near hx t h (fun _ hj => (mem_filter.mp hj).2))
  have hc' : Sᶜ.card ≤ 2 := by
    by_contra! h
    apply htn
    apply near hy t h
    intro j hj
    exact (ht j).resolve_left (fun e => (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _,e⟩))
  rw [card_compl,Fintype.card_fin] at hc'
  have hcard : (S.erase i).card = 1 := by rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hcard
  have hj' := mem_erase.mp (show j ∈ S.erase i from hj.symm ▸ mem_singleton_self j)
  refine ⟨j,hj'.1,?_⟩
  have hS : S = {j,i} := by
    rw [pair_comm,← hj,insert_erase hi]
  have ht' : mix x y S = t := by
    funext k
    by_cases hk : k ∈ S
    · simp [mix,hk,(mem_filter.mp hk).2]
    have hne : t k ≠ x k := fun h => hk (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [mix,ite_eq_right hk,(ht k).resolve_left hne]
  rw [edge,← hS,ht']
  exact htn

theorem edge_flip (B : Tensor) (x y : Flag p) {i j k l : Fin 4} (hd : distinct i j k l) :
    edge B x y i j = edge B y x k l := by
  unfold edge
  congr 1
  funext a
  by_cases e : a = i
  · subst a; simp [mix,hd.2.1,hd.2.2.1]
  have he := mem_erase.mpr (show a ≠ i ∧ a ∈ univ from ⟨e,mem_univ _⟩)
  rw [erase_three hd] at he
  simp only [mem_insert,mem_singleton] at he
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd
  rcases he with rfl|rfl|rfl <;>
    simp [mix,e,hjk,hjl,hkl,Ne.symm hjk,Ne.symm hjl,Ne.symm hkl]

theorem active_row (hx : B ∈ A x) (hy : B ∈ A y) (ha : Balanced x)
    (ho : ∀ i, x i ≠ y i) {r : ℝ} (hb : ∀ j, |(B j : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    {i j k l : Fin 4} (hd : distinct i j k l) :
    ¬ (edge B x y i j = 0 ∧ edge B x y i k = 0 ∧ edge B x y i l = 0) := by
  obtain ⟨a,hai,he⟩ := active_edge hx hy ha ho hb hr hn i
  have hh := mem_erase.mpr (show a ≠ i ∧ a ∈ univ from ⟨hai,mem_univ _⟩)
  rw [erase_three hd] at hh
  simp only [mem_insert,mem_singleton] at hh
  rintro ⟨hj,hk,hl⟩
  rcases hh with rfl|rfl|rfl <;> contradiction

theorem active_triangle (hx : B ∈ A x) (hy : B ∈ A y) (ha : Balanced y)
    (ho : ∀ i, x i ≠ y i) {r : ℝ} (hb : ∀ j, |(B j : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    {i j k l : Fin 4} (hd : distinct i j k l) :
    ¬ (edge B x y i k = 0 ∧ edge B x y i l = 0 ∧ edge B x y k l = 0) := by
  rw [edge_flip B x y (i := i) (j := k) (k := j) (l := l) (by unfold distinct at *; tauto),
    edge_flip B x y (i := i) (j := l) (k := j) (l := k) (by unfold distinct at *; tauto),
    edge_flip B x y (i := k) (j := l) (k := j) (l := i) (by unfold distinct at *; tauto)]
  exact active_row hy hx ha (fun m => Ne.symm (ho m)) hb hr hn
    (by unfold distinct at *; tauto)

/-- The vanished coordinate in a plane witness determines a splitting
after a permutation. The other fixed position comes from the exclusion
of distance three. -/
theorem order (hy : B ∈ A y) (hz : B ∈ A z) (ha : Balanced y)
    {r : ℝ} (hb : ∀ j, |(B j : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    {i k : Fin 4} (hi : y i = z i) (hk : y k ≠ z k) :
    ∃ j l, distinct i j k l ∧ y j = z j := by
  have hik : i ≠ k := by intro h; subst k; contradiction
  have h : ((univ.erase i).erase k).card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hik,mem_univ _⟩),
      card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  obtain ⟨j,l,hjl,he⟩ := card_eq_two.mp h
  have hjs : j ∈ (univ.erase i).erase k := by simp [he]
  have hls : l ∈ (univ.erase i).erase k := by simp [he]
  simp only [mem_erase,mem_univ,and_true] at hjs hls
  have hd : distinct i j k l := by unfold distinct; tauto
  by_cases hj : y j = z j
  · exact ⟨j,l,hd,hj⟩
  refine ⟨l,j,by unfold distinct; tauto,?_⟩
  by_contra hl
  apply forbid_three ha hy hz i hi _ hb hr hn
  intro u hu
  have hh := mem_erase.mpr (show u ≠ i ∧ u ∈ univ from ⟨hu,mem_univ _⟩)
  rw [erase_three hd] at hh
  simp only [mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl <;> assumption

def Split (B : Tensor) (x y : Flag p) : Prop :=
  ∃ i j k l, distinct i j k l ∧ edge B x y i j = 0 ∧ edge B x y k l = 0 ∧
    edge B x y i k * edge B x y j l = edge B x y i l * edge B x y j k

theorem opposite_plane (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (hw : B ∈ A w) (ha : Balanced y) (h₂ : (2:ZMod p) ≠ 0)
    {r : ℝ} (hb : ∀ j, |(B j : ℝ)| ≤ r)
    (hr : 2*r^2 < ((p : ℝ)^((49 : ℝ)/100))^2) (hn : B ≠ 0)
    (hy' : ∀ i, x i ≠ y i) (hz' : ∀ i, x i ≠ z i) (hw' : ∀ i, x i ≠ w i)
    (hne : y ≠ z) {i : Fin 4} (hi : y i = z i) (hi' : y i ≠ w i) :
    Split B x y := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  obtain ⟨j,l,hd,hj⟩ := order hy hz ha hb hr hn hi hk
  let u := fun m => ratio (hy' m) (hz' m)
  let v := fun m => ratio (hy' m) (hw' m)
  have hu := kernel hx hy hz u hd
  rw [(u i).vanishes.mpr hi, (u j).vanishes.mpr hj] at hu
  have hv := kernel hx hy hw v hd
  refine ⟨i,j,k,l,hd,?_⟩
  exact four_plane h₂ (mt (u k).vanishes.mp hk) (mt (v i).vanishes.mp hi')
    hu hv (active_triangle hx hy ha hy' hb hr hn hd)

theorem opposite_line (hx : B ∈ A x) (hy : B ∈ A y) (hz : B ∈ A z)
    (h₂ : (2:ZMod p) ≠ 0)
    (hy' : ∀ i, x i ≠ y i) (hz' : ∀ i, x i ≠ z i) (he : ∀ i, y i ≠ z i)
    {i j k l : Fin 4} (hd : distinct i j k l) :
    4*edge B x y i k*edge B x y i l*edge B x y j k*edge B x y j l =
      (edge B x y i j * edge B x y k l -
       edge B x y i k * edge B x y j l - edge B x y i l * edge B x y j k)^2 := by
  let u := fun m => ratio (hy' m) (hz' m)
  exact gram_minor h₂ (mt (u i).vanishes.mp (he i)) (mt (u j).vanishes.mp (he j))
    (mt (u k).vanishes.mp (he k)) (mt (u l).vanishes.mp (he l)) (kernel hx hy hz u hd)

end
end TwoMarked.Incidence.Chart

#print axioms TwoMarked.Incidence.Chart.opposite_plane
#print axioms TwoMarked.Incidence.Chart.opposite_line
