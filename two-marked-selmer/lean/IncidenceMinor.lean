import IncidencePlane

/-! Passing the vanishing minors out of an adapted basis. -/
namespace TwoMarked.Incidence.Chart
open Function (update update_eq_self update_of_ne update_self)
open Finset TwoMarked.Flags TwoMarked.Transference TwoMarked.Incidence.Algebra
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {B : Tensor} {x y z w : Flag p}

def minor (B : Tensor) (D : Finset (Fin 4)) (t u : Flag p) : ZMod p :=
  value B t * value B u - value B (mix t u D) * value B (mix u t D)

theorem symmetric (B : Tensor) (D : Finset (Fin 4)) (t u : Flag p) :
    minor B D t u = minor B D u t := by
  unfold minor
  ring

theorem step {a b c : Pt p} (R : Ratio a b c) (B : Tensor) (D : Finset (Fin 4))
    (t u : Flag p) (i : Fin 4) :
    minor B D (update t i c) u =
      R.u * (R.s * minor B D (update t i a) u + minor B D (update t i b) u) := by
  unfold minor
  by_cases h : i ∈ D
  · have h₁ (k : Pt p) : mix (update t i k) u D = update (mix t u D) i k := by
      funext j
      by_cases e : j = i
      · subst j; simp [mix,h]
      simp [mix,e]
    have h₂ (k : Pt p) : mix u (update t i k) D = mix u t D := by
      funext j
      by_cases e : j = i
      · subst j; simp [mix,h]
      simp [mix,e]
    simp_rw [h₁,h₂]
    rw [expand R,expand R]
    ring
  have h₁ (k : Pt p) : mix (update t i k) u D = mix t u D := by
    funext j
    by_cases e : j = i
    · subst j; simp [mix,h]
    simp [mix,e]
  have h₂ (k : Pt p) : mix u (update t i k) D = update (mix u t D) i k := by
    funext j
    by_cases e : j = i
    · subst j; simp [mix,h]
    simp [mix,e]
  simp_rw [h₁,h₂]
  rw [expand R,expand R]
  ring

theorem propagate (ho : ∀ i, x i ≠ y i) (D : Finset (Fin 4)) (u : Flag p)
    (h : ∀ S, minor B D (mix x y S) u = 0) (t : Flag p) : minor B D t u = 0 := by
  suffices hh : ∀ E : Finset (Fin 4), ∀ v : Flag p,
      (∀ i ∉ E, v i = x i ∨ v i = y i) → minor B D v u = 0 from
    hh univ t (by simp)
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro v hv
    let S := univ.filter fun i => v i = x i
    have he : mix x y S = v := by
      funext i
      rcases hv i (by simp) with h₁|h₁
      · simp [mix,S,h₁]
      simp [mix,S,h₁,(ho i).symm]
    rw [← he,h]
  | @insert i E _ ih =>
    intro v hv
    have hh (a : Pt p) (ha : a = x i ∨ a = y i) : minor B D (update v i a) u = 0 := by
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j; rw [update_self]; exact ha
      rw [update_of_ne e]
      exact hv j (by simp [e,hj])
    have h₁ := hh _ (.inl rfl)
    by_cases e : x i = v i
    · rwa [e,update_eq_self] at h₁
    have e' := step (ratio (ho i) e) B D v u i
    rw [update_eq_self,h₁,hh _ (.inr rfl),mul_zero,add_zero,mul_zero] at e'
    exact e'

theorem propagate_both (ho : ∀ i, x i ≠ y i) (D : Finset (Fin 4))
    (h : ∀ S T, minor B D (mix x y S) (mix x y T) = 0) (t u : Flag p) :
    minor B D t u = 0 := by
  apply propagate ho
  intro S
  rw [symmetric]
  apply propagate ho
  intro T
  rw [symmetric]
  exact h S T

theorem mixed_single (hy : B ∈ A y) (x : Flag p) (i : Fin 4) :
    value B (mix x y {i}) = 0 := by
  rw [← insert_empty_eq, mix_insert,mix_empty]
  exact (vanishes hy).2 _ _

theorem mixed_three (hx : B ∈ A x) (y : Flag p) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    value B (mix x y {i,j,k}) = 0 := by
  apply near hx _ (T := {i,j,k}) (by simp [hij,hik,hjk])
  intro a ha
  simp [mix,ha]

theorem mixed_four (hx : B ∈ A x) (y : Flag p) {i j k l : Fin 4}
    (hd : distinct i j k l) : value B (mix x y {i,j,k,l}) = 0 := by
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd
  apply near hx _ (T := {i,j,k,l}) (by simp [hij,hik,hil,hjk,hjl,hkl])
  intro a ha
  simp [mix,ha]

def piece (i j : Fin 4) (a b : ZMod p) (S : Finset (Fin 4)) : ZMod p :=
  if S = {i} then a else if S = {j} then b else 0

theorem subsets {i j : Fin 4} {S : Finset (Fin 4)} (hs : S ⊆ {i,j}) :
    S = ∅ ∨ S = {i} ∨ S = {j} ∨ S = {i,j} := by
  simp only [Finset.subset_iff,mem_insert,mem_singleton] at hs
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · right; right; right; ext a; simp; grind
  · right; left; ext a; simp; grind
  · right; right; left; ext a; simp; grind
  · left; ext a; simp; grind

theorem split_piece (hx : B ∈ A x) (hy : B ∈ A y)
    {i j k l : Fin 4} (hd : distinct i j k l)
    (he : edge B x y i j = 0) (hf : edge B x y k l = 0)
    (hdet : edge B x y i k * edge B x y j l = edge B x y i l * edge B x y j k) :
    ∃ a b c d : ZMod p, ∀ U ⊆ ({i,j} : Finset (Fin 4)), ∀ V ⊆ ({k,l} : Finset (Fin 4)),
      value B (mix x y (U ∪ V)) = piece i j a b U * piece k l c d V := by
  obtain ⟨a,b,c,d,h⟩ := split_bilinear hdet
  have h₁ := h 1 0 1 0
  have h₂ := h 1 0 0 1
  have h₃ := h 0 1 1 0
  have h₄ := h 0 1 0 1
  have edge' (m n : Fin 4) : edge B x y m n = value B (mix x y {m,n}) := by
    rw [edge_comm, edge]
  simp [edge'] at h₁ h₂ h₃ h₄ he hf
  have hq := mixed_four hx y (i:=k) (j:=i) (k:=j) (l:=l) (by unfold distinct at *; tauto)
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hd
  have hijk := mixed_three hx y hij hik hjk
  have hijl := mixed_three hx y hij hil hjl
  have hikl := mixed_three hx y hik.symm hkl hil
  have hjkl := mixed_three hx y hjk.symm hkl hjl
  have hp : ({i,j} : Finset (Fin 4)) ≠ {i} := fun e => hij (by
    have h : j ∈ ({i} : Finset (Fin 4)) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    exact (mem_singleton.mp h).symm)
  have hp' : ({k,l} : Finset (Fin 4)) ≠ {k} := fun e => hkl (by
    have h : l ∈ ({k} : Finset (Fin 4)) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    exact (mem_singleton.mp h).symm)
  refine ⟨a,b,c,d,?_⟩
  intro U hU V hV
  rcases subsets hU with rfl|rfl|rfl|rfl <;> rcases subsets hV with rfl|rfl|rfl|rfl <;>
    simp [piece,hp,hp',hij,hij.symm,hkl,hkl.symm,mix_empty,(vanishes hy).1,mixed_single hy,
      h₁,h₂,h₃,h₄,he,hf,hq,hijk,hijl,hikl,hjkl]

theorem split_minor (hx : B ∈ A x) (hy : B ∈ A y) (ho : ∀ i, x i ≠ y i)
    (hs : Split B x y) :
    ∃ D : Finset (Fin 4), D.card = 2 ∧ ∀ t u : Flag p, minor B D t u = 0 := by
  obtain ⟨i,j,k,l,hd,he,hf,hm⟩ := hs
  obtain ⟨a,b,c,d,h⟩ := split_piece hx hy hd he hf hm
  let D := ({i,j} : Finset (Fin 4))
  let E := ({k,l} : Finset (Fin 4))
  have hmem (m : Fin 4) : m ∈ E ↔ m ∉ D := by
    by_cases hmi : m = i
    · subst m; simp [D,E,hd.2.1,hd.2.2.1]
    have h₁ := mem_erase.mpr (show m ≠ i ∧ m ∈ univ from ⟨hmi,mem_univ _⟩)
    rw [erase_three hd] at h₁
    simp only [mem_insert,mem_singleton] at h₁
    rcases h₁ with rfl|rfl|rfl
    · simp [D,E,hd.2.2.2.1,hd.2.2.2.2.1]
    · simp [D,E,hmi,hd.2.2.2.1.symm]
    · simp [D,E,hmi,hd.2.2.2.2.1.symm]
  refine ⟨D,by simp [D,hd.1],?_⟩
  apply propagate_both ho
  intro S T
  have hmix (P Q : Finset (Fin 4)) :
      mix (mix x y P) (mix x y Q) D = mix x y ((P ∩ D) ∪ (Q ∩ E)) := by
    funext m
    by_cases hmd : m ∈ D <;> simp [mix,hmem,hmd]
  have hp (P : Finset (Fin 4)) : P = (P ∩ D) ∪ (P ∩ E) := by
    ext m
    by_cases hmd : m ∈ D <;> simp [hmem,hmd]
  have h₁ (P : Finset (Fin 4)) :
      value B (mix x y P) = piece i j a b (P ∩ D) * piece k l c d (P ∩ E) := by
    have hv := h _ (inter_subset_right (s₁ := P) (s₂ := D)) _
      (inter_subset_right (s₁ := P) (s₂ := E))
    rwa [← hp P] at hv
  unfold minor
  rw [hmix,hmix,h₁,h₁,h _ (inter_subset_right ..) _ (inter_subset_right ..),
    h _ (inter_subset_right ..) _ (inter_subset_right ..)]
  ring

end
end TwoMarked.Incidence.Chart

#print axioms TwoMarked.Incidence.Chart.split_minor
