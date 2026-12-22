import Mathlib

/-!
# A bound for singularities of a nonzero multiaffine form on a finite grid

It is enough that along each coordinate line two zeros force every
point to vanish. No degree, dimension or variety library is required.
-/

namespace TwoMarked.Incidence.Grid
open Finset Function
open scoped Classical
noncomputable section

variable {α : Type*} [Fintype α] {n : ℕ}
abbrev Point (n : ℕ) (α : Type*) := Fin n → α

def LinearLines (P : Point n α → Prop) : Prop :=
  ∀ (x : Point n α) (i : Fin n) (a b : α), a ≠ b →
    P (update x i a) → P (update x i b) → ∀ c, P (update x i c)

def zeros (P : Point n α → Prop) := univ.filter P
def singular (P : Point n α → Prop) :=
  univ.filter (fun x => P x ∧ ∀ i a, P (update x i a))

def prepend (a : α) (x : Point n α) : Point (n+1) α := Fin.cons a x
def drop (x : Point (n+1) α) : Point n α := Fin.tail x

omit [Fintype α] in
theorem restore (x : Point (n+1) α) : prepend (x 0) (drop x) = x := Fin.cons_self_tail x

omit [Fintype α] in
theorem drop_inj {x y : Point (n+1) α} (h : drop x = drop y) (h0 : x 0 = y 0) : x = y :=
  (restore x).symm.trans ((congrArg₂ prepend h0 h).trans (restore y))

/-- All but the exceptional fibres are singletons or empty. -/
theorem fibre (S : Finset (Point (n+1) α)) (R E : Finset (Point n α))
    (h : ∀ x ∈ S, drop x ∈ R)
    (he : ∀ x ∈ S, ∀ y ∈ S, drop x = drop y → x 0 ≠ y 0 → drop x ∈ E) :
    S.card ≤ Fintype.card α * E.card + R.card := by
  rw [← card_filter_add_card_filter_not (s := S) (fun x => drop x ∈ E)]
  apply Nat.add_le_add
  · rw [← card_univ, ← card_product]
    apply card_le_card_of_injOn (fun x => (x 0,drop x))
    · exact fun _ hx => mem_product.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · intro x _ y _ hh
      exact drop_inj (congrArg Prod.snd hh) (congrArg Prod.fst hh)
  · apply card_le_card_of_injOn drop
    · exact fun x hx => h x (mem_filter.mp hx).1
    · intro x hx y hy e
      obtain ⟨hx,hne⟩ := mem_filter.mp hx
      apply drop_inj e
      exact by_contradiction fun h₀ => hne (he x hx y (mem_filter.mp hy).1 e h₀)

def slice (P : Point (n+1) α → Prop) (a : α) (x : Point n α) := P (prepend a x)

omit [Fintype α] in
theorem slice_lines {P : Point (n+1) α → Prop} (hl : LinearLines P) (a : α) :
    LinearLines (slice P a) := by
  intro x i b c h hb hc d
  simp only [slice,prepend,Fin.cons_update] at hb hc ⊢
  exact hl _ _ _ _ h hb hc d

omit [Fintype α] in
theorem first_line {P : Point (n+1) α → Prop} (hl : LinearLines P) (x : Point n α)
    {a b : α} (hne : a ≠ b) (ha : P (prepend a x)) (hb : P (prepend b x))
    (c : α) : P (prepend c x) := by
  have h := hl (prepend a x) 0 a b hne
  simp only [prepend,Fin.update_cons_zero] at h
  exact h ha hb c

theorem zero_step {P : Point (n+1) α → Prop} (hl : LinearLines P) (a : α) :
    (zeros P).card ≤ Fintype.card α * (zeros (slice P a)).card + Fintype.card α^n := by
  have hh := fibre (zeros P) univ (zeros (slice P a)) (fun _ _ => mem_univ _)
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at hh
  apply hh
  intro x hx y hy e hne
  apply mem_filter.mpr
  refine ⟨mem_univ _, first_line hl _ hne ?_ ?_ a⟩
  · rw [restore]
    exact (mem_filter.mp hx).2
  · rw [e,restore]
    exact (mem_filter.mp hy).2

theorem singular_step {P : Point (n+1) α → Prop} (hl : LinearLines P) (a : α) :
    (singular P).card ≤ Fintype.card α * (singular (slice P a)).card +
      (zeros (slice P a)).card := by
  have hp (x) (hx : x ∈ singular P) : drop x ∈ zeros (slice P a) := by
    have hh := (mem_filter.mp hx).2.2 0 a
    rw [← restore x] at hh
    simp only [prepend,Fin.update_cons_zero] at hh
    exact mem_filter.mpr ⟨mem_univ _,hh⟩
  apply fibre _ _ _ hp
  intro x hx y hy e hne
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hp x hx)).2,?_⟩
  intro i b
  apply first_line hl _ hne
  · unfold prepend
    rw [Fin.cons_update]
    exact (show P (update (prepend (x 0) (drop x)) i.succ b) from by
      rw [restore]; exact (mem_filter.mp hx).2.2 _ _)
  · rw [e]
    unfold prepend
    rw [Fin.cons_update]
    exact (show P (update (prepend (y 0) (drop y)) i.succ b) from by
      rw [restore]; exact (mem_filter.mp hy).2.2 _ _)

/-- Recurrences yield n q^(n-1) zeros and choose(n,2) q^(n-2) singular
points for q = #α. Multiplication by q avoids truncated subtraction. -/
theorem bounds {P : Point n α → Prop} (hl : LinearLines P) (x : Point n α) (hx : ¬ P x) :
    Fintype.card α * (zeros P).card ≤ n * Fintype.card α^n ∧
    2 * Fintype.card α^2 * (singular P).card ≤ n*(n-1) * Fintype.card α^n := by
  induction n with
  | zero =>
    have hz : zeros P = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun y hy => hx ((Subsingleton.elim y x) ▸ (mem_filter.mp hy).2))
    have hs : singular P = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun y hy => hx ((Subsingleton.elim y x) ▸ (mem_filter.mp hy).2.1))
    simp [hz,hs]
  | succ n ih =>
    let q := Fintype.card α
    have hn : ¬slice P (x 0) (drop x) := by unfold slice; rw [restore]; exact hx
    obtain ⟨hz,hs⟩ := ih (slice_lines hl (x 0)) (drop x) hn
    constructor
    · refine (Nat.mul_le_mul_left q (zero_step hl (x 0))).trans ?_
      change q * (q * _ + q ^ n) ≤ (n+1) * q^(n+1)
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_left q hz]
    · refine (Nat.mul_le_mul_left (2*q^2) (singular_step hl (x 0))).trans ?_
      have hn' : n*(n-1) + n = n^2 := by cases n <;> simp; ring
      rw [Nat.add_sub_cancel,pow_succ q n]
      change 2*q^2*(q*_+_) ≤ (n+1)*n*(q^n*q)
      nlinarith only [Nat.mul_le_mul_left q hs,Nat.mul_le_mul_left (2*q) hz,
        congrArg (fun k => k*q^n*q) hn']

theorem four {P : Point 4 α → Prop} (hl : LinearLines P) (x : Point 4 α) (hx : ¬P x) :
    (singular P).card ≤ 6 * Fintype.card α^2 := by
  have h := (bounds hl x hx).2
  have hq := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨x 0⟩)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * Fintype.card α^2 by positivity)
  exact h.trans_eq (by norm_num; ring)

end
end TwoMarked.Incidence.Grid

#print axioms TwoMarked.Incidence.Grid.four

