import TransferencePencilShift

/-! # Integral four-row count for a shifted Gram matrix of rank one -/

noncomputable section
namespace TwoMarked.Incidence.Pencil
open Finset
open scoped Classical

abbrev Rows := Block × Block × Block × Block

def Good (r : ℝ) (x : Rows) :=
  Bounded r x.1 ∧ Bounded r x.2.1 ∧ Bounded r x.2.2.1 ∧ Bounded r x.2.2.2 ∧
    Defect x.1 x.2.1 x.2.2.1 x.2.2.2

variable {r : ℝ} {u v w : Block}

theorem rows_four (hr : 1 ≤ r) (S : Finset Rows) (h : ∀ x ∈ S, Good r x)
    (he : ∀ x ∈ S, x.1 = u ∧ x.2.1 = v ∧ x.2.2.1 = w) :
    (S.card:ℝ) ≤ 6*r := by
  let f (x : Rows) := x.2.2.2
  have hi : Set.InjOn f S := by
    intro x hx y hy heq
    obtain ⟨h₁,h₂,h₃⟩ := he _ hx
    obtain ⟨k₁,k₂,k₃⟩ := he _ hy
    exact Prod.ext (h₁.trans k₁.symm)
      (Prod.ext (h₂.trans k₂.symm) (Prod.ext (h₃.trans k₃.symm) heq))
  rw [← card_image_of_injOn hi]
  apply fourth_card (u:=u) (v:=v) (w:=w) hr
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (h x hx).2.2.2.1
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨rfl,rfl,rfl⟩ := he _ hx
  exact (h x hx).2.2.2.2

theorem rows_three (hr : 1 ≤ r) (S : Finset Rows) (h : ∀ x ∈ S, Good r x)
    (he : ∀ x ∈ S, x.1 = u ∧ x.2.1 = v) : (S.card:ℝ) ≤ (54*r^3)*(6*r) := by
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e,card_empty,Nat.cast_zero]
    positivity
  let f (x : Rows) := x.2.2.1
  have hu : inner u u ≠ 0 := by
    rw [← (he _ hx).1]
    exact (h x hx).2.2.2.2.1
  have hk : ((S.image f).card:ℝ) ≤ 54*r^3 := by
    apply third_card hr hu
    · intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      exact (h x hx).2.2.1
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    rw [← (he _ hx).1]
    exact (h x hx).2.2.2.2.2.2.2.1
  apply le_trans _ (mul_le_mul_of_nonneg_right hk (by positivity))
  apply cover S _ (fun w x => f x = w) (fun x hx => ⟨_,mem_image_of_mem f hx,rfl⟩)
  intro w _ T ht hw
  exact rows_four hr T (fun x hx => h x (ht hx))
    (fun x hx => ⟨(he x (ht hx)).1,(he x (ht hx)).2,hw x hx⟩)

theorem defect_count {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ S : Finset (Block × Block × Block × Block),
      (∀ x ∈ S, Bounded r x.1 ∧ Bounded r x.2.1 ∧ Bounded r x.2.2.1 ∧ Bounded r x.2.2.2 ∧
        Defect x.1 x.2.1 x.2.2.1 x.2.2.2) →
        (S.card:ℝ) ≤ C * r^(10+ε) := by
  obtain ⟨K,hK,hk⟩ := count hε
  refine ⟨324*K,by positivity,?_⟩
  intro r hr S h
  let f (x : Rows) := (x.1,x.2.1)
  have hb := hk r hr (S.image f) (by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact ⟨(h x hx).1,(h x hx).2.1,(h x hx).2.2.2.2.repeated⟩)
  apply le_trans _ ((mul_le_mul_of_nonneg_right hb (by positivity :
    0 ≤ (54*r^3)*(6*r))).trans_eq ?_)
  · apply cover S _ (fun t x => f x = t) (fun x hx => ⟨_,mem_image_of_mem f hx,rfl⟩)
    intro t _ T ht he
    exact rows_three (u:=t.1) (v:=t.2) hr T (fun x hx => h x (ht hx))
      (fun x hx => ⟨congrArg (Prod.fst (β:=Block)) (he x hx),congrArg Prod.snd (he x hx)⟩)
  rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity),
    show r^(6:ℝ) = r^6 by norm_num, show r^(10:ℝ) = r^10 by norm_num]
  ring

end TwoMarked.Incidence.Pencil

#print axioms TwoMarked.Incidence.Pencil.defect_count
